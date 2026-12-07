module

public import Main

/-!
# Proofs of the main results

Each statement of `Challenge` is proved by the corresponding theorem of the
formalization, whose definitions are the ones `Challenge` restates.
-/

@[expose] public section

set_option autoImplicit false

namespace MaxLatInexpressibility

open Temporal Temporal.TPTLQueues

/-- No continuous-time TPTL formula defines maximum latency, stated with
cumulative counts as `a(t) ≤ d(t + δ)`, on valid queue traces. -/
theorem tptl_not_expresses_maxLatency {Clock : Type*} [DecidableEq Clock]
    {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ φ : TPTL TwoBlockTime.Phase.QueueAtom Clock,
      ∀ Q : Queue, TPTL.Holds Q.signal φ ↔
        ∀ t : Time, Q.arrivalCount t ≤
          Q.departureCount ⟨(t : ℝ) + δ, add_nonneg t.property hδ.le⟩ :=
  Temporal.TPTLQueues.not_defines_cumulative_maxLatency_of_pos hδ

/-- The same separation under non-strict until. -/
theorem tptl_nonStrict_not_expresses_maxLatency {Clock : Type*} [DecidableEq Clock]
    {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ φ : TPTL TwoBlockTime.Phase.QueueAtom Clock,
      ∀ Q : Queue, TPTL.NonStrictHolds Q.signal φ ↔
        ∀ t : Time, Q.arrivalCount t ≤
          Q.departureCount ⟨(t : ℝ) + δ, add_nonneg t.property hδ.le⟩ :=
  Temporal.TPTLQueues.not_defines_cumulative_maxLatency_nonStrict_of_pos hδ

/-- No continuous-time MTL formula with rational interval endpoints defines
maximum latency on valid queue traces. -/
theorem mtl_not_expresses_maxLatency {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ φ : MTL TwoBlockTime.Phase.QueueAtom,
      ∀ Q : Queue, MTL.Holds Q.signal φ ↔ Q.MaxLatency δ :=
  Temporal.MTL.not_defines_maximumLatency_of_pos hδ

theorem mtl_nonStrict_not_expresses_maxLatency {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ φ : MTL TwoBlockTime.Phase.QueueAtom,
      ∀ Q : Queue, MTL.NonStrictHolds Q.signal φ ↔ Q.MaxLatency δ :=
  Temporal.MTL.not_defines_maximumLatency_nonStrict_of_pos hδ

/-- No Boolean STL formula over the cumulative arrival and departure counts
whose delay sets are finite Boolean combinations of rational thresholds
defines maximum latency, under any of the three until conventions. -/
theorem stl_not_expresses_maxLatency
    (convention : STL.UntilConvention) (Δ : ℝ) (hΔ : 0 < Δ) :
    ¬ ∃ φ : STL.Formula, STL.RationalIntervals.UsesIntervals φ ∧
      STL.ExpressesOnStrictWords convention Δ φ :=
  STL.RationalIntervals.not_defines_maximumLatency_of_pos convention hΔ

/-- The same separation for finite Boolean combinations of real thresholds. -/
theorem stl_real_endpoints_not_expresses_maxLatency
    (convention : STL.UntilConvention) (Δ : ℝ) (hΔ : 0 < Δ) :
    ¬ ∃ φ : STL.Formula, STL.RealIntervals.UsesIntervals φ ∧
      STL.ExpressesOnStrictWords convention Δ φ :=
  STL.RealIntervals.not_defines_maximumLatency_of_pos convention hΔ

open LHA.Core LHA.General Common.Labels

/-- No linear hybrid automaton with finitely many locations and variables
and countably many edges accepts exactly the maximum-latency words among
finite timed words in which all arrivals precede all departures. -/
theorem lha_not_expresses_maxLatency {Loc Var EdgeId : Type}
    [Fintype Loc] [Fintype Var] [Countable EdgeId]
    (A : LinearHybridAutomaton Loc Var QueueLabel EdgeId)
    (δ : ℝ) (hδ : 0 < δ) :
    ¬ DefinesCLStrictScheduleMaxLat A δ :=
  LHA.General.unrestrictedFiniteLHA_not_expresses_maxLat A δ hδ

/-- The LHA separation for any fixed initial valuation. -/
theorem lha_not_expresses_maxLatency_from_initial_valuation {Loc Var EdgeId : Type}
    [Fintype Loc] [Fintype Var] [DecidableEq Var] [Countable EdgeId]
    (A : LinearHybridAutomaton Loc Var QueueLabel EdgeId) (v0 : LHValuation Var)
    (δ : ℝ) (hδ : 0 < δ) :
    ¬ (∀ n (arr dep : Fin n → ℝ),
      LHA.Words.StrictSchedule arr → LHA.Words.StrictSchedule dep →
      (∀ i, 0 ≤ arr i) → (∀ i, 0 ≤ dep i) → (∀ i j, arr i < dep j) →
      (CLAcceptsFrom A v0 (absoluteQueueWord arr dep) ↔
        Common.Queue.MaxLat (LHA.Words.scheduleTrace arr dep) δ)) :=
  LHA.General.arbitraryInitialLHA_not_expresses_maxLat A v0 δ hδ

attribute [local instance] LHA.General.instFintypeQueueLabel in
/-- The LHA separation for the integer-coefficient Cassez–Larsen syntax. -/
theorem cassezLarsen_not_expresses_maxLatency {Loc Var EdgeId : Type}
    [Fintype Loc] [Fintype Var] [Fintype EdgeId]
    (A : CLAutomaton Loc Var QueueLabel EdgeId)
    (δ : ℝ) (hδ : 0 < δ) :
    ¬ DefinesCLStrictScheduleMaxLat A.toReal δ :=
  LHA.General.cassezLarsen_not_expresses_maxLat A δ hδ

/-- The separation for stopwatch automata, and hence for timed automata. -/
theorem stopwatch_not_expresses_maxLatency {Loc Var EdgeId : Type}
    [Fintype Loc] [Fintype Var] [Countable EdgeId]
    (A : StopwatchTau Loc Var QueueLabel EdgeId) (δ : ℝ) (hδ : 0 < δ) :
    ¬ DefinesCLStrictScheduleMaxLat A.toLHA δ :=
  LHA.General.stopwatchTau_not_expresses_maxLat A δ hδ

end MaxLatInexpressibility
