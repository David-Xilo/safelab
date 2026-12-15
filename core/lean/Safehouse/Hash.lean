module

public section

namespace Safehouse.Hash

/-- SHA-1. Only for the name-based UUID of `process_uid`, whose formula needs it. -/
@[extern "safehouse_sha1"] opaque sha1 (data : @& ByteArray) : ByteArray

@[extern "safehouse_sha256"] opaque sha256 (data : @& ByteArray) : ByteArray

@[extern "safehouse_hmac_sha256"] opaque hmacSha256 (key data : @& ByteArray) : ByteArray

/-- Equal non-empty contents, in time that depends only on the length. Empty arrays return
`false` so a failed digest never verifies against another. -/
@[extern "safehouse_ct_eq"] opaque ctEq (a b : @& ByteArray) : Bool

end Safehouse.Hash
