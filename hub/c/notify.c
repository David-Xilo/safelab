/* systemd's notify protocol (sd_notify(3)) for the unit's watchdog (plan D40): one datagram to
   $NOTIFY_SOCKET, a path or an abstract name after '@'. Without the variable it sends nothing.
   Also kills a spawned notifier's whole process group on timeout. */
#include <lean/lean.h>
#include <signal.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/types.h>
#include <sys/un.h>
#include <unistd.h>

/* 0 nothing to send to, 1 sent, 2 a send that failed. BaseIO UInt8 returns unboxed uint8_t. */
LEAN_EXPORT uint8_t hub_notify(b_lean_obj_arg text) {
  const char *path = getenv("NOTIFY_SOCKET");
  struct sockaddr_un addr = { .sun_family = AF_UNIX };
  size_t n = path ? strlen(path) : 0;
  if (n < 2 || n >= sizeof addr.sun_path || (path[0] != '/' && path[0] != '@'))
    return 0;
  memcpy(addr.sun_path, path, n);
  if (path[0] == '@') addr.sun_path[0] = 0;
  int fd = socket(AF_UNIX, SOCK_DGRAM | SOCK_CLOEXEC, 0);
  if (fd < 0) return 2;
  size_t size = lean_string_size(text) - 1;
  ssize_t sent = sendto(fd, lean_string_cstr(text), size, MSG_NOSIGNAL, (struct sockaddr *)&addr,
                        (socklen_t)(offsetof(struct sockaddr_un, sun_path) + n));
  close(fd);
  return sent == (ssize_t)size ? 1 : 2;
}

/* Kill the process group of a child spawned with setsid := true. */
LEAN_EXPORT lean_obj_res hub_kill_pgrp(uint32_t pid) {
  if (pid > 1 && pid <= 0x7fffffffu) kill(-(pid_t)pid, SIGKILL);
  return lean_io_result_mk_ok(lean_box(0));
}
