/-!
The unit's watchdog (plan D40): after each pass the daemon tells systemd it is alive, through
`c/notify.c`. A pass that never ends sends nothing, and systemd restarts the daemon once
`WatchdogSec` runs out. Outside systemd, with no `NOTIFY_SOCKET`, it sends nothing.
-/

namespace Hub.Notify

/-- 0 nothing to send to, 1 sent, 2 a send that failed. -/
@[extern "hub_notify"]
opaque send (text : @& String) : BaseIO UInt8

/-- The watchdog's ping; whether a send failed. -/
def alive : BaseIO Bool := do
  return (← send "WATCHDOG=1") == 2

end Hub.Notify
