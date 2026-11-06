import LHA.Core.StandardSWAEmbedding

/-!
# Stopwatch automata with unobservable delays

The Cassez--Larsen extension adds silent edges and locations in which elapsed
time is omitted from the observed timed word.  Its stopwatches retain rates
zero or one, and its assignments are resets.  The real-linear LHA semantics
below is the direct interpretation of that syntax.
-/

namespace LHA.Core

open LHA.Automata
open LHA.Words

noncomputable section

structure CLSWAEdge (Loc Clock Label : Type) where
  source : Loc
  guard : ClockConstraint Clock
  label : Option Label
  resets : Clock → Bool
  target : Loc

structure CassezLarsenStopwatchAutomaton
    (Loc Clock Label EdgeId : Type) where
  initial : Loc
  accepting : Loc → Prop
  observable : Loc → Bool
  invariant : Loc → ClockConstraint Clock
  rate : Loc → Clock → Bool
  edge : EdgeId → CLSWAEdge Loc Clock Label

def cassezLarsenToRealLHA [Fintype Clock] [DecidableEq Clock]
    (A : CassezLarsenStopwatchAutomaton Loc Clock Label EdgeId) :
    LinearHybridAutomaton Loc Clock Label EdgeId where
  initial := A.initial
  accepting := A.accepting
  observable := A.observable
  invariant := fun q => translateClockConstraint (A.invariant q)
  lowerRate := fun q x => if A.rate q x then 1 else 0
  upperRate := fun q x => if A.rate q x then 1 else 0
  rateBounds := fun _ _ => le_rfl
  edge := fun e =>
    { source := (A.edge e).source
      guard := translateClockConstraint (A.edge e).guard
      label := (A.edge e).label
      assignment := resetAssignment (A.edge e).resets
      target := (A.edge e).target }

def CLSWAAcceptsObserved [Fintype Clock] [DecidableEq Clock]
    (A : CassezLarsenStopwatchAutomaton Loc Clock Label EdgeId)
    (w : AbsoluteTimedWord Label) : Prop :=
  LHAAcceptsObserved (cassezLarsenToRealLHA A) w

def CLSWADefinesStrictScheduleMaxLat [Fintype Clock]
    [DecidableEq Clock]
    (A : CassezLarsenStopwatchAutomaton Loc Clock
      Common.Labels.QueueLabel EdgeId)
    (δ : ℝ) : Prop :=
  ∀ n (arr dep : Fin n → ℝ),
    StrictSchedule arr → StrictSchedule dep →
    (∀ i, 0 ≤ arr i) → (∀ i, 0 ≤ dep i) →
    (∀ i j, arr i < dep j) →
    (CLSWAAcceptsObserved A (absoluteQueueWord arr dep) ↔
      Common.Queue.MaxLat (scheduleTrace arr dep) δ)

theorem cassezLarsen_polyhedralInvariants [Fintype Clock]
    [DecidableEq Clock]
    (A : CassezLarsenStopwatchAutomaton Loc Clock Label EdgeId)
    (hinvariant : ∀ q, StandardLocationInvariant (A.invariant q)) :
    ∀ q, PolyhedralConstraint ((cassezLarsenToRealLHA A).invariant q) := by
  intro q
  exact translate_standardInvariant_polyhedral (hinvariant q)

theorem cassezLarsenSWA_not_defines_fixedMaxLat {d : ℕ}
    [Countable EdgeId]
    (A : CassezLarsenStopwatchAutomaton Loc (Fin d)
      Common.Labels.QueueLabel EdgeId)
    (hinvariant : ∀ q, StandardLocationInvariant (A.invariant q))
    (δ : ℝ) (hδ : 0 < δ) :
    ¬ CLSWADefinesStrictScheduleMaxLat A δ := by
  intro hdefines
  exact polyhedralLHA_not_defines_fixedMaxLat
    (cassezLarsenToRealLHA A)
    (cassezLarsen_polyhedralInvariants A hinvariant) δ hδ hdefines

/-- Timed-language equivalence transfers the separation.  Together with the
Cassez--Larsen translation from LHA to stopwatch automata with unobservable
delays, this gives the LHA corollary without imposing a particular encoding
of the translation in the statement. -/
theorem lha_not_defines_via_cassezLarsen_equivalence {d : ℕ}
    [Countable EdgeIdA] [Fintype VarB]
    (A : CassezLarsenStopwatchAutomaton LocA (Fin d)
      Common.Labels.QueueLabel EdgeIdA)
    (B : LinearHybridAutomaton LocB VarB
      Common.Labels.QueueLabel EdgeIdB)
    (hinvariant : ∀ q, StandardLocationInvariant (A.invariant q))
    (hequivalent : ∀ w,
      CLSWAAcceptsObserved A w ↔ LHAAcceptsObserved B w)
    (δ : ℝ) (hδ : 0 < δ) :
    ¬ DefinesStrictScheduleMaxLat B δ := by
  intro hdefines
  apply cassezLarsenSWA_not_defines_fixedMaxLat A hinvariant δ hδ
  intro n arr dep harr hdep harr0 hdep0 hcross
  exact (hequivalent (absoluteQueueWord arr dep)).trans
    (hdefines n arr dep harr hdep harr0 hdep0 hcross)

end

end LHA.Core
