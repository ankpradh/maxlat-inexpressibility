module

/-! # Arrival and departure labels for timed words -/

@[expose] public section

namespace Common.Labels

inductive QueueLabel where
  | arrival
  | departure
  deriving DecidableEq

end Common.Labels
