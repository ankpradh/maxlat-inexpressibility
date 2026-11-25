module

public import LHA.General.ReindexCLRuns

/-!
# Maximum-latency separation with unrestricted linear invariants

No linear hybrid automaton accepts exactly the maximum-latency words among the
finite timed words in which every arrival precedes every departure, where
acceptance is `CLAcceptsObserved`. Invariants and guards may be arbitrary
finite Boolean combinations of linear tests, and locations may be observable
or unobservable, with silent edges and nondeterministic rate intervals. The
last theorem applies this to a `CLAutomaton` through `CLAutomaton.toReal`.
-/

@[expose] public section

namespace LHA.General
open LHA.Core LHA.Words Common.Queue
open Common.Labels
noncomputable section

local instance instFintypeQueueLabel : Fintype QueueLabel :=
  ⟨{.arrival, .departure}, by intro a; cases a <;> simp⟩

def DefinesCLStrictScheduleMaxLat [Fintype Var]
    (A : LinearHybridAutomaton Loc Var QueueLabel EdgeId) (δ : ℝ) : Prop :=
  ∀ n (arr dep : Fin n → ℝ),
    StrictSchedule arr → StrictSchedule dep →
    (∀ i, 0 ≤ arr i) → (∀ i, 0 ≤ dep i) →
    (∀ i j, arr i < dep j) →
    (CLAcceptsObserved A (absoluteQueueWord arr dep) ↔
      MaxLat (scheduleTrace arr dep) δ)

theorem unrestrictedLHA_not_expresses_maxLat
    [Fintype Loc] [Countable EdgeId]
    (A : LinearHybridAutomaton Loc (Fin d) QueueLabel EdgeId)
    (δ : ℝ) (hδ : 0 < δ) :
    ¬ DefinesCLStrictScheduleMaxLat A δ := by
  intro hdefines
  let e := Fintype.equivFin (WorkVar d)
  let B := reindexAutomaton (normalizedLHA A) e
  have hfree : InvariantFree B :=
    reindex_invariant_free _ e (normalizedLHA_invariant_free A)
  have hB : DefinesStrictScheduleMaxLat B δ := by
    intro n arr dep harr hdep harr0 hdep0 hcross
    exact (reindex_language_equivalence (normalizedLHA A) e _).trans
      ((normalization_language_equivalence A _).symm.trans
        (hdefines n arr dep harr hdep harr0 hdep0 hcross))
  exact invariantFreeLHA_not_defines_fixedMaxLat B hfree δ hδ hB

theorem unrestrictedFiniteLHA_not_expresses_maxLat
    [Fintype Loc] [Fintype Var] [Countable EdgeId]
    (A : LinearHybridAutomaton Loc Var QueueLabel EdgeId)
    (δ : ℝ) (hδ : 0 < δ) :
    ¬ DefinesCLStrictScheduleMaxLat A δ := by
  intro hdefines
  let e := Fintype.equivFin Var
  have hrenamed : DefinesCLStrictScheduleMaxLat (reindexAutomaton A e) δ := by
    intro n arr dep harr hdep harr0 hdep0 hcross
    exact (reindex_CLlanguage_equivalence A e _).trans
      (hdefines n arr dep harr hdep harr0 hdep0 hcross)
  exact unrestrictedLHA_not_expresses_maxLat (reindexAutomaton A e) δ hδ hrenamed

theorem cassezLarsen_not_expresses_maxLat
    [Fintype Loc] [Fintype Var] [Fintype EdgeId]
    (A : CLAutomaton Loc Var QueueLabel EdgeId)
    (δ : ℝ) (hδ : 0 < δ) :
    ¬ DefinesCLStrictScheduleMaxLat A.toReal δ :=
  unrestrictedFiniteLHA_not_expresses_maxLat A.toReal δ hδ

end
end LHA.General
