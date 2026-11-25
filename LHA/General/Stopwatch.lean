module

public import LHA.General.Separation
public import LHA.General.FullRunEquivalence

/-!
# Stopwatch automata with Boolean affine guards

In a `StopwatchTau`, every variable has rate zero or one in each location. Guards and invariants
may be arbitrary Boolean combinations of affine comparisons, and each reset
sets a variable to its own fixed nonnegative real constant. Runs allow silent
transitions and unobservable delays.
-/

@[expose] public section

namespace LHA.General

open LHA.Core Common.Labels

noncomputable section

structure StopwatchTau (Loc Var Label EdgeId : Type) [Fintype Var] where
  toLHA : LinearHybridAutomaton Loc Var Label EdgeId
  running : Loc → Var → Bool
  lower : ∀ q x, toLHA.lowerRate q x = if running q x then 1 else 0
  upper : ∀ q x, toLHA.upperRate q x = if running q x then 1 else 0
  resets : EdgeId → Var → Bool
  resetValue : EdgeId → Var → ℝ
  resetNonnegative : ∀ e x, 0 ≤ resetValue e x
  assignment : ∀ e v x,
    (toLHA.edge e).assignment.apply v x =
      if resets e x then resetValue e x else v x

def StopwatchTau.accepts [Fintype Var]
    (A : StopwatchTau Loc Var Label EdgeId) (w : AbsoluteTimedWord Label) : Prop :=
  CLAcceptsObserved A.toLHA w

/-- This uses the same all-arrivals-before-departures subclass as the LHA
theorem, so it also excludes expression on all valid finite queue traces. -/
theorem stopwatchTau_not_expresses_maxLat
    [Fintype Loc] [Fintype Var] [Countable EdgeId]
    (A : StopwatchTau Loc Var QueueLabel EdgeId) (δ : ℝ) (hδ : 0 < δ) :
    ¬ DefinesCLStrictScheduleMaxLat A.toLHA δ :=
  unrestrictedFiniteLHA_not_expresses_maxLat A.toLHA δ hδ

end
end LHA.General
