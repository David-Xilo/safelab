# Push policy, in Lean 4

A formal model of the hub's push notification policy and machine-checked proofs of its
guarantees. Remote push notifications are currently disabled in the hub daemon, so this
package serves as the verified specification for when push delivery returns.

## What is modelled

[`PushPolicy/Model.lean`](PushPolicy/Model.lean) models one daemon pass of the push
decision and send loop over alert rows (rule, state, timestamps, and folded/lost counts):

- the notice limit: a 7th notice in a clock hour is refused;
- the fold: pushes held in an earlier hour become one "N more" push;
- an incident push for each New incident with a member at High to Fatal that is neither
  late nor `test`, once;
- the weekly digest's push;
- dropping a push whose incident was acknowledged or resolved;
- retries: a push pending for over an hour is lost, and one lost push counts the alerts in
  them (a lost "N more" push counting as its N);
- the cap: 6 capped pushes per UTC clock hour; "N more", the digest, and the lost push
  (`UNCAPPED`) sit outside it;
- delivery outcomes where the push endpoint accepts all, some, or none of a pass's posts.

## What is proved

Every theorem holds for every run (any incidents, notices, digests, endpoint behaviour,
and clock) unless it states a precondition.

| Theorem | File | Says |
|---|---|---|
| `cap_holds` | [Cap.lean](PushPolicy/Cap.lean) | At most 6 capped pushes are sent in any UTC clock hour, even if the clock stands still or goes back |
| `day_cap_holds` | [Cap.lean](PushPolicy/Cap.lean) | At most 144 capped pushes in a UTC day |
| `uncapped_never_held` | [Rows.lean](PushPolicy/Rows.lean) | "N more", the digest's, and the lost push are never held |
| `incident_push_needs_a_pushing_member` | [Rows.lean](PushPolicy/Rows.lean) | An incident push names an incident a pass saw New with a push-eligible member |
| `late_or_test_never_pushes`, `medium_only_never_pushes` | [Rows.lean](PushPolicy/Rows.lean) | Late, `test`, and Medium-or-lower members never trigger a push |
| `dropped_only_after_ack` | [Rows.lean](PushPolicy/Rows.lean) | A push is dropped only when a pass saw its incident acknowledged or resolved |
| `lost_never_silent` | [Told.lean](PushPolicy/Told.lean) | While any push is lost, one pending lost push counts the alerts in every lost push (1 each, N for a lost "N more" push) |
| `new_high_has_a_push` | [Accounts.lean](PushPolicy/Accounts.lean) | After a pass, every incident it saw New with a push-eligible member has a push |
| `held_this_hour` | [Accounts.lean](PushPolicy/Accounts.lean) | After a pass, every held push was held in that pass's clock hour |
| `good_pass_accounts` | [Accounts.lean](PushPolicy/Accounts.lean) | After a pass in which the endpoint accepted every post, every push is delivered (directly or in a count), dropped after acknowledgement/resolution, or held in this hour |

## Verified edge-case traces

[`PushPolicy/Findings.lean`](PushPolicy/Findings.lean) checks three subtle behaviours by
evaluation, recorded in `traces.json`:

1. **A lost "N more" push counts its inner alerts.** `lost_fold_counts_its_alerts` checks
   that a lost fold of 2 incidents counts as 2, matching `lost_never_silent`.
2. **Up to 8 total pushes in a recovery hour.** Across an hour boundary after failures, two
   "N more" pushes plus 6 capped pushes can go out (`eight_in_an_hour`); the cap of 6
   capped pushes still holds.
3. **Holding when nothing was sent.** When posts fail, a pass still holds overflow beyond
   its remaining room (`held_with_none_sent`) so those alerts fold in the next hour.

## Checks

```sh
./check.sh
```

[`check.sh`](check.sh) refuses `sorry`, `admit`, `axiom`, and `native_decide`, builds every
proof, and verifies that `traces.json` matches `lake exe traces` (49 runs: 9 hand-written
and 40 pseudo-random).
