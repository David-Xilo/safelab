import PkgGuard.Net

/-!
# ELF `.go.buildinfo` reader

Reads Go's embedded build information (`debug/buildinfo` format) directly from ELF64 and ELF32
executables without invoking an external `go` binary, so the audit works under
`NoNewPrivileges=yes` even when `go` on the host is a snap.

- Locates the `.go.buildinfo` section (falling back to `.noptrdata`, `.data`, or `PT_LOAD`
  segments for stripped binaries without section headers).
- Verifies the 14-byte `\xff Go buildinf:` magic, pointer size (`4` or `8`), endianness, and
  version flag.
- Supports both Go 1.18+ inline varint-prefixed `(vers, mod)` strings and pre-Go 1.18
  pointer-based headers resolved through `PT_LOAD` segments.
- Strips Go's 16-byte `infoStart`/`infoEnd` module framing before UTF-8 decoding.
- All reads are strictly bounded (`O_NOFOLLOW | O_NONBLOCK`, `S_ISREG`, <= 4 MiB per read) so
  large or hostile files never exhaust memory or panic.
-/

namespace PkgGuard.GoBuildInfo

/-- Extracted Go toolchain version and module info lines (unframed, UTF-8). -/
structure BuildInfo where
  goVersion : String
  mod : String
  deriving DecidableEq, Repr

/-- Hard safety bounds for hostile ELF headers and buildinfo payloads. -/
def maxBuildInfoBytes : Nat := 4 * 1024 * 1024
def maxHeaderTableBytes : Nat := 4 * 1024 * 1024
def maxStrTabBytes : Nat := 4 * 1024 * 1024
def maxSearchBytes : Nat := 64 * 1024
def maxSearchSegments : Nat := 16
def maxFileOffset : Nat := 1 <<< 62

/-- 14-byte Go buildinfo magic: `"\xff Go buildinf:"`. -/
def magic : ByteArray :=
  ByteArray.mk #[0xff, 0x20, 0x47, 0x6f, 0x20, 0x62, 0x75, 0x69, 0x6c, 0x64, 0x69, 0x6e, 0x66, 0x3a]

def buildInfoHeaderSize : Nat := 32
def buildInfoAlign : Nat := 16

/-! ## Bounds-checked integer and varint decoding -/

def u16? (le : Bool) (b : ByteArray) (off : Nat) : Option Nat :=
  if off + 2 ≤ b.size then
    let b0 := b[off]!.toNat
    let b1 := b[off + 1]!.toNat
    some (if le then b0 + (b1 <<< 8) else (b0 <<< 8) + b1)
  else none

def u32? (le : Bool) (b : ByteArray) (off : Nat) : Option Nat :=
  if off + 4 ≤ b.size then
    let b0 := b[off]!.toNat
    let b1 := b[off + 1]!.toNat
    let b2 := b[off + 2]!.toNat
    let b3 := b[off + 3]!.toNat
    some (if le then b0 + (b1 <<< 8) + (b2 <<< 16) + (b3 <<< 24)
          else (b0 <<< 24) + (b1 <<< 16) + (b2 <<< 8) + b3)
  else none

def u64? (le : Bool) (b : ByteArray) (off : Nat) : Option Nat := do
  guard (off + 8 ≤ b.size)
  let lo ← u32? le b (if le then off else off + 4)
  let hi ← u32? le b (if le then off + 4 else off)
  return lo + (hi <<< 32)

def ptr? (le is64 : Bool) (b : ByteArray) (off : Nat) : Option Nat :=
  if is64 then u64? le b off else u32? le b off

/-- Standard ULEB128 unsigned varint (`encoding/binary.Uvarint`), bounded to 10 bytes. -/
def decodeUvarint (b : ByteArray) (start : Nat) : Option (Nat × Nat) :=
  go 0 0 start
where
  go (idx acc pos : Nat) : Option (Nat × Nat) :=
    if h : idx < 10 then
      if pos ≥ b.size then none
      else
        let byte := b[pos]!.toNat
        if byte < 0x80 then
          if idx == 9 && byte > 1 then none
          else some (acc + (byte <<< (7 * idx)), pos + 1)
        else
          go (idx + 1) (acc + ((byte &&& 0x7f) <<< (7 * idx))) (pos + 1)
    else none
  termination_by 10 - idx

def hasMagicAt (b : ByteArray) (off : Nat) : Bool :=
  if off + magic.size > b.size then false
  else Id.run do
    for i in [0:magic.size] do
      if b[off + i]! != magic[i]! then return false
    return true

/-- Searches 16-byte aligned offsets in `b` for the 14-byte Go buildinfo magic. -/
def findMagicAligned (b : ByteArray) : Option Nat := Id.run do
  let mut off := 0
  while off + buildInfoHeaderSize ≤ b.size do
    if hasMagicAt b off then return some off
    off := off + buildInfoAlign
  return none

/-- Strips Go's 16-byte `infoStart` and 16-byte `infoEnd` framing from raw module info bytes,
matching `debug/buildinfo.readRawBuildInfo`. -/
def stripModFraming (modBytes : ByteArray) : ByteArray :=
  if modBytes.size ≥ 33 && modBytes[modBytes.size - 17]! == 0x0a then
    modBytes.extract 16 (modBytes.size - 16)
  else
    ByteArray.empty

/-! ## ELF32 / ELF64 header, section, and program-header parsing -/

structure ElfHeader where
  is64 : Bool
  le : Bool
  phoff : Nat
  shoff : Nat
  phentsize : Nat
  phnum : Nat
  shentsize : Nat
  shnum : Nat
  shstrndx : Nat
  deriving Repr

structure SectionHeader where
  nameOff : Nat
  shType : Nat
  offset : Nat
  size : Nat
  link : Nat
  deriving Repr, Inhabited

structure LoadSeg where
  flags : Nat
  offset : Nat
  vaddr : Nat
  filesz : Nat
  deriving Repr

def shtNobits : Nat := 8
def ptLoad : Nat := 1
def pfWrite : Nat := 2
def shnXindex : Nat := 0xffff

def parseElfHeader (hdr : ByteArray) : Option ElfHeader := do
  guard (hdr.size ≥ 52)
  guard (hdr[0]! == 0x7f && hdr[1]! == 0x45 && hdr[2]! == 0x4c && hdr[3]! == 0x46)
  let is64 ← match hdr[4]! with
    | 1 => some false
    | 2 => some true
    | _ => none
  let le ← match hdr[5]! with
    | 1 => some true
    | 2 => some false
    | _ => none
  guard (hdr[6]! == 1)
  if is64 then
    guard (hdr.size ≥ 64)
    return {
      is64, le,
      phoff := ← u64? le hdr 32,
      shoff := ← u64? le hdr 40,
      phentsize := ← u16? le hdr 54,
      phnum := ← u16? le hdr 56,
      shentsize := ← u16? le hdr 58,
      shnum := ← u16? le hdr 60,
      shstrndx := ← u16? le hdr 62 }
  else
    return {
      is64, le,
      phoff := ← u32? le hdr 28,
      shoff := ← u32? le hdr 32,
      phentsize := ← u16? le hdr 42,
      phnum := ← u16? le hdr 44,
      shentsize := ← u16? le hdr 46,
      shnum := ← u16? le hdr 48,
      shstrndx := ← u16? le hdr 50 }

def parseSectionHeader (is64 le : Bool) (b : ByteArray) (base : Nat) : Option SectionHeader := do
  let nameOff ← u32? le b base
  let shType ← u32? le b (base + 4)
  if is64 then
    return {
      nameOff, shType,
      offset := ← u64? le b (base + 24),
      size := ← u64? le b (base + 32),
      link := ← u32? le b (base + 40) }
  else
    return {
      nameOff, shType,
      offset := ← u32? le b (base + 16),
      size := ← u32? le b (base + 20),
      link := ← u32? le b (base + 24) }

def parseProgramHeader (is64 le : Bool) (b : ByteArray) (base : Nat) : Option LoadSeg := do
  let pType ← u32? le b base
  guard (pType == ptLoad)
  if is64 then
    let flags ← u32? le b (base + 4)
    let offset ← u64? le b (base + 8)
    let vaddr ← u64? le b (base + 16)
    let filesz ← u64? le b (base + 32)
    guard (filesz > 0)
    return { flags, offset, vaddr, filesz }
  else
    let offset ← u32? le b (base + 4)
    let vaddr ← u32? le b (base + 8)
    let filesz ← u32? le b (base + 16)
    let flags ← u32? le b (base + 24)
    guard (filesz > 0)
    return { flags, offset, vaddr, filesz }

/-- Extracts a NUL-terminated section name of at most 64 bytes from `.shstrtab`. -/
def sectionNameAt (strtab : ByteArray) (off : Nat) : Option String := Id.run do
  if off ≥ strtab.size then return none
  let limit := min strtab.size (off + 64)
  let mut i := off
  while i < limit do
    if strtab[i]! == 0 then
      return String.fromUTF8? (strtab.extract off i)
    i := i + 1
  return none

/-- Translates a virtual address range `[vaddr, vaddr + len)` to a file offset using `PT_LOAD`. -/
def vaddrToOffset (segs : Array LoadSeg) (vaddr len : Nat) : Option Nat :=
  segs.findSome? fun s =>
    if s.vaddr ≤ vaddr && vaddr + len ≤ s.vaddr + s.filesz then
      let fileOff := s.offset + (vaddr - s.vaddr)
      if fileOff + len ≤ maxFileOffset then some fileOff else none
    else none

/-! ## Monadic reader (works over in-memory `ByteArray` or bounded file `pread`) -/

private def safeRead {m : Type → Type} [Monad m]
    (readAt : Nat → Nat → m (Option ByteArray)) (off len : Nat) : m (Option ByteArray) := do
  if len == 0 then return some ByteArray.empty
  if off ≥ maxFileOffset || len > maxBuildInfoBytes || off + len > maxFileOffset then
    return none
  readAt off len

private def loadProgramHeaders {m : Type → Type} [Monad m]
    (readAt : Nat → Nat → m (Option ByteArray)) (eh : ElfHeader) : m (Array LoadSeg) := do
  let minSize := if eh.is64 then 56 else 32
  if eh.phoff == 0 || eh.phnum == 0 || eh.phentsize < minSize || eh.phentsize > 256 then
    return #[]
  let total := eh.phnum * eh.phentsize
  if total > maxHeaderTableBytes then return #[]
  let some raw ← safeRead readAt eh.phoff total | return #[]
  if raw.size < total then return #[]
  let mut segs : Array LoadSeg := #[]
  for i in [0:eh.phnum] do
    if let some s := parseProgramHeader eh.is64 eh.le raw (i * eh.phentsize) then
      segs := segs.push s
  return segs

private def loadSections {m : Type → Type} [Monad m]
    (readAt : Nat → Nat → m (Option ByteArray)) (eh : ElfHeader) :
    m (Option (Array SectionHeader × ByteArray)) := do
  let minSize := if eh.is64 then 64 else 40
  if eh.shoff == 0 || eh.shentsize < minSize || eh.shentsize > 256 then
    return none
  let mut shnum := eh.shnum
  let mut shstrndx := eh.shstrndx
  if shnum == 0 || shstrndx == shnXindex then
    let some s0Raw ← safeRead readAt eh.shoff eh.shentsize | return none
    let some s0 := parseSectionHeader eh.is64 eh.le s0Raw 0 | return none
    if shnum == 0 then shnum := s0.size
    if shstrndx == shnXindex then shstrndx := s0.link
  if shnum == 0 || shstrndx ≥ shnum then return none
  if shnum > maxHeaderTableBytes / eh.shentsize then return none
  let total := shnum * eh.shentsize
  let some raw ← safeRead readAt eh.shoff total | return none
  if raw.size < total then return none
  let mut secs : Array SectionHeader := #[]
  for i in [0:shnum] do
    let some sh := parseSectionHeader eh.is64 eh.le raw (i * eh.shentsize) | return none
    secs := secs.push sh
  let some strSec := secs[shstrndx]? | return none
  if strSec.shType == shtNobits || strSec.size == 0 || strSec.size > maxStrTabBytes then
    return none
  let some strtab ← safeRead readAt strSec.offset strSec.size | return none
  if strtab.size < strSec.size then return none
  return some (secs, strtab)

private def readGoStringPtr {m : Type → Type} [Monad m]
    (readAt : Nat → Nat → m (Option ByteArray)) (segs : Array LoadSeg)
    (biLe is64Ptr : Bool) (ptrSize hdrAddr : Nat) : m (Option ByteArray) := do
  let some hdrOff := vaddrToOffset segs hdrAddr (2 * ptrSize) | return none
  let some hdrBytes ← safeRead readAt hdrOff (2 * ptrSize) | return none
  if hdrBytes.size < 2 * ptrSize then return none
  let some strAddr := ptr? biLe is64Ptr hdrBytes 0 | return none
  let some strLen := ptr? biLe is64Ptr hdrBytes ptrSize | return none
  if strLen == 0 then return some ByteArray.empty
  if strLen > maxBuildInfoBytes then return none
  let some strOff := vaddrToOffset segs strAddr strLen | return none
  let some strBytes ← safeRead readAt strOff strLen | return none
  if strBytes.size < strLen then return none
  return some strBytes

/-- Parses a `.go.buildinfo` block starting at offset 0 (which begins with `magic`). -/
private def parseBuildInfoBlock {m : Type → Type} [Monad m]
    (readAt : Nat → Nat → m (Option ByteArray)) (eh : ElfHeader)
    (segs? : Option (Array LoadSeg)) (data : ByteArray) : m (Option BuildInfo) := do
  if data.size < buildInfoHeaderSize || !hasMagicAt data 0 then return none
  let ptrSize := data[14]!.toNat
  if ptrSize != 4 && ptrSize != 8 then return none
  let flags := data[15]!
  let biLe := (flags &&& 0x1) == 0
  let isInline := (flags &&& 0x2) != 0
  let (versBytes, modBytes) ←
    if isInline then
      let some (versLen, p1) := decodeUvarint data buildInfoHeaderSize | return none
      if versLen > maxBuildInfoBytes || p1 + versLen > data.size then return none
      let vb := data.extract p1 (p1 + versLen)
      let some (modLen, p2) := decodeUvarint data (p1 + versLen) | return none
      if modLen > maxBuildInfoBytes || p2 + modLen > data.size then return none
      let mb := data.extract p2 (p2 + modLen)
      pure (vb, mb)
    else
      let segs ← match segs? with
        | some s => pure s
        | none => loadProgramHeaders readAt eh
      let is64Ptr := ptrSize == 8
      let some versPtr := ptr? biLe is64Ptr data 16 | return none
      let some modPtr := ptr? biLe is64Ptr data (16 + ptrSize) | return none
      let some vb ← readGoStringPtr readAt segs biLe is64Ptr ptrSize versPtr | return none
      let some mb ← readGoStringPtr readAt segs biLe is64Ptr ptrSize modPtr | return none
      pure (vb, mb)
  let modInner := stripModFraming modBytes
  let some goVersion := String.fromUTF8? versBytes | return none
  let some mod := String.fromUTF8? modInner | return none
  if goVersion.isEmpty then return none
  return some { goVersion, mod }

private def searchRegion {m : Type → Type} [Monad m]
    (readAt : Nat → Nat → m (Option ByteArray)) (eh : ElfHeader)
    (segs? : Option (Array LoadSeg)) (fileOff fileLen : Nat) : m (Option BuildInfo) := do
  if fileLen < buildInfoHeaderSize then return none
  let probeLen := min fileLen maxSearchBytes
  let some chunk ← safeRead readAt fileOff probeLen | return none
  let some pos := findMagicAligned chunk | return none
  let rem := min (fileLen - pos) maxBuildInfoBytes
  let block ←
    if pos + rem ≤ chunk.size then
      pure (chunk.extract pos (pos + rem))
    else
      let some full ← safeRead readAt (fileOff + pos) rem | return none
      pure full
  parseBuildInfoBlock readAt eh segs? block

/-- Reads Go build info from an abstract bounded random-access byte source. -/
def readFrom {m : Type → Type} [Monad m]
    (readAt : Nat → Nat → m (Option ByteArray)) : m (Option BuildInfo) := do
  let some hdrBytes ← safeRead readAt 0 64 | return none
  let some eh := parseElfHeader hdrBytes | return none
  let secs? ← loadSections readAt eh
  -- Fast path: explicit `.go.buildinfo` section (present in almost all Go ELF binaries).
  if let some (secs, strtab) := secs? then
    let mut buildInfoSec : Option SectionHeader := none
    let mut noptrSec : Option SectionHeader := none
    let mut dataSec : Option SectionHeader := none
    for s in secs do
      if s.shType == shtNobits || s.size < buildInfoHeaderSize then continue
      match sectionNameAt strtab s.nameOff with
      | some ".go.buildinfo" => buildInfoSec := some s
      | some ".noptrdata" => if noptrSec.isNone then noptrSec := some s
      | some ".data" => if dataSec.isNone then dataSec := some s
      | _ => pure ()
    if let some s := buildInfoSec then
      let len := min s.size maxBuildInfoBytes
      if let some data ← safeRead readAt s.offset len then
        if let some pos := findMagicAligned data then
          let block := if pos == 0 then data else data.extract pos data.size
          if let some bi ← parseBuildInfoBlock readAt eh none block then
            return some bi
    -- Fallback sections when `.go.buildinfo` was merged into `.noptrdata` / `.data`.
    for s? in [noptrSec, dataSec] do
      if let some s := s? then
        if let some bi ← searchRegion readAt eh none s.offset s.size then
          return some bi
  -- Stripped-binary fallback: scan `PT_LOAD` segments (writable segments first, then others).
  let segs ← loadProgramHeaders readAt eh
  let writable := segs.filter fun s => (s.flags &&& pfWrite) != 0
  let readonly := segs.filter fun s => (s.flags &&& pfWrite) == 0
  let ordered := (writable ++ readonly).extract 0 maxSearchSegments
  for s in ordered do
    if let some bi ← searchRegion readAt eh (some segs) s.offset s.filesz then
      return some bi
  return none

/-- Pure in-memory ELF `.go.buildinfo` parser over a `ByteArray` (for unit tests and vectors). -/
def parseBytes (data : ByteArray) : Option BuildInfo :=
  readFrom (m := Id) fun off len =>
    if off ≥ data.size then some ByteArray.empty
    else some (data.extract off (min data.size (off + len)))

/-- Reads Go build info from an ELF file on disk using bounded `O_NOFOLLOW | O_NONBLOCK` `pread`.
Returns `none` for non-ELF files, non-Go binaries, symlinks, special files, or unreadable files. -/
def readFile (path : System.FilePath) : IO (Option BuildInfo) :=
  readFrom fun off len => do
    try
      let b ← Net.preadRegular path.toString off.toUInt64 len.toUSize
      return some b
    catch _ =>
      return none

end PkgGuard.GoBuildInfo
