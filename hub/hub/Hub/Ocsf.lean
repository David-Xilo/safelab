/-!
The OCSF ids the hub reads and writes, by name (D33). `Proofs` holds each `Status` and `Severity`
id and each label equal to `safehouse-core`'s contract: the daemon imports none of the contract's
JSON, so the Lean compiler stays out of its binary. A migration's `NOT IN (1, 2)` stays as written
(D2): a migration is history, not a reader of these names.
-/

namespace Hub.Ocsf

/-- `status_id`. -/
def statusNew : Int := 1
def statusInProgress : Int := 2
def statusSuppressed : Int := 3
def statusResolved : Int := 4

/-- Its owner has not closed it. -/
def isOpen (status : Int) : Bool :=
  status == statusNew || status == statusInProgress

/-- The open statuses as SQL: `status_id IN {openStatuses}`. -/
def openStatuses : String := s!"({statusNew}, {statusInProgress})"

/-- `severity_id`. -/
def severityNone : Int := 0
def severityInfo : Int := 1
def severityLow : Int := 2
def severityMedium : Int := 3
def severityHigh : Int := 4
def severityCritical : Int := 5
def severityFatal : Int := 6
def severityOther : Int := 99

/-- Info or Low as SQL: `severity_id IN {infoOrLow}`. -/
def infoOrLow : String := s!"({severityInfo}, {severityLow})"

/-- `activity_id` of an Incident Finding. -/
def activityCreate : Int := 1
def activityUpdate : Int := 2
def activityClose : Int := 3

/-- The Incident Finding's class and category. -/
def classIncident : Int := 2005
def categoryFindings : Int := 2

/-- What the sniffer's documents say: its process activity's launch and its process class. -/
def activityLaunch : Int := 1
def classProcess : Int := 1007

/-- The four words a finding's rating takes. -/
def labelBenign : String := "benign"
def labels : List String := [labelBenign, "real", "routine", "test"]

/-- `analytic.type_id` of the sniffer's three rule kinds with their own words. -/
def analyticBaseline : Int := 2
def analyticJudge : Int := 4
def analyticIntel : Int := 9

end Hub.Ocsf
