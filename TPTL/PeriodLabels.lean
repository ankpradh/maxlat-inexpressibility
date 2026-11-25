module

public import TPTL.Periods

/-! # Event labels and order within a period -/

@[expose] public section

namespace Temporal.TwoBlockTime
namespace Phase

inductive QueueAtom where
  | arrival | departure
  deriving DecidableEq, Repr

def label : Phase a d → Set QueueAtom
  | .arrivals (.event _) => {.arrival}
  | .departures (.event _) => {.departure}
  | _ => ∅

theorem arrival_before_iff {p q : DenseBlock.Point a} :
    before (.arrivals p : Phase a d) (.arrivals q) ↔
      DenseBlock.Point.before p q := by
  simp only [before, coord]
  constructor <;> intro h
  · apply (DenseBlock.Point.before_iff_coord_lt p q).mpr
    linarith
  · have := (DenseBlock.Point.before_iff_coord_lt p q).mp h
    linarith

theorem departure_before_iff {p q : DenseBlock.Point d} :
    before (.departures p : Phase a d) (.departures q) ↔
      DenseBlock.Point.before p q := by
  simp only [before, coord]
  constructor <;> intro h
  · apply (DenseBlock.Point.before_iff_coord_lt p q).mpr
    linarith
  · have := (DenseBlock.Point.before_iff_coord_lt p q).mp h
    linarith


end Phase
end Temporal.TwoBlockTime
