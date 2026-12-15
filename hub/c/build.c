#include <lean/lean.h>

#ifndef HUB_VERSION
#error "lakefile.lean passes HUB_VERSION"
#endif

LEAN_EXPORT lean_obj_res hub_build_version(void) { return lean_mk_string(HUB_VERSION); }
