module

public import TPTL.SignalRepresentation
public import TPTL.PositiveLatency

/-!
# Maximum-latency separation on standard timed state sequences

Every valid queue used in the periodic separation has a timed state sequence
with exactly its arrival and departure signal. We transport the checked EF
countermodels and the explicit-definition theorem through this correspondence.

The encoding theorem concerns explicit TPTL definitions. It does not assume
that arbitrary transformations of input traces are expressible in TPTL.
-/

@[expose] public section

namespace Temporal.TPTLQueues

open TwoBlockTime

noncomputable section

private theorem locallyFinite_range (f : ℕ → Time)
    (hf : ∀ H : ℝ, ∃ N : ℕ, ∀ n, N ≤ n → H < (f n : ℝ)) :
    LocallyFiniteTimes (Set.range f) := by
  intro H
  obtain ⟨N, hN⟩ := hf H
  apply ((Finset.range N).finite_toSet.image f).subset
  rintro t ⟨⟨n, rfl⟩, hn⟩
  refine ⟨n, ?_, rfl⟩
  simp only [Finset.mem_coe, Finset.mem_range]
  by_contra h
  exact (not_lt_of_ge hn) (hN n (by omega))

theorem Queue.signal_finitelyVariable (Q : Queue) : FinitelyVariable Q.signal := by
  let C := Set.range Q.arrival ∪ Set.range Q.departure
  have ha : LocallyFiniteTimes (Set.range Q.arrival) := locallyFinite_range _ (by
    intro H
    obtain ⟨N, hN⟩ := Q.locallyFinite H
    exact ⟨N, fun n hn => (hN n hn).1⟩)
  have hd : LocallyFiniteTimes (Set.range Q.departure) := locallyFinite_range _ (by
    intro H
    obtain ⟨N, hN⟩ := Q.locallyFinite H
    exact ⟨N, fun n hn => (hN n hn).2⟩)
  refine ⟨C, ha.union hd, ?_⟩
  intro t u htu hfree
  have hempty : ∀ v ∈ Set.Icc t u, Q.signal v = ∅ := by
    intro v hv
    ext p
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hp
    apply hfree v _ hv
    cases p with
    | arrival => exact Or.inl hp
    | departure => exact Or.inr hp
  rw [hempty t ⟨le_rfl, htu⟩, hempty u ⟨htu, le_rfl⟩]

def Queue.intervalPresentation (Q : Queue) : TimedStateSequence Phase.QueueAtom :=
  Q.signal_finitelyVariable.exists_presentation.choose

@[simp] theorem Queue.intervalPresentation_signal (Q : Queue) :
    Q.intervalPresentation.signal = Q.signal :=
  Q.signal_finitelyVariable.exists_presentation.choose_spec

theorem Queue.intervalPresentation_sat (Q : Queue)
    [DecidableEq Clock] (φ : TPTL Phase.QueueAtom Clock) (t : Time)
    (η : TPTL.Valuation Clock) :
    Q.intervalPresentation.Sat t η φ ↔ TPTL.Sat Q.signal t η φ := by
  rw [Q.intervalPresentation.sat_iff_signal, Q.intervalPresentation_signal]

/-- The interval countermodels have the same event times as the queue
countermodels, with no change of encoding or of the game strategy. -/
theorem interval_countermodels_of_pos [DecidableEq Clock]
    (φ : TPTL Phase.QueueAtom Clock) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K L : Queue, K.MaxLatency δ ∧ ¬ L.MaxLatency δ ∧
      (K.intervalPresentation.Holds φ ↔ L.intervalPresentation.Holds φ) := by
  obtain ⟨K, L, hK, hL, he⟩ := validQueue_countermodels_of_pos φ hδ
  refine ⟨K, L, hK, hL, ?_⟩
  simpa only [TimedStateSequence.holds_iff_signal, Queue.intervalPresentation_signal] using he

theorem not_defines_intervalQueues_of_pos [DecidableEq Clock]
    {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ φ : TPTL Phase.QueueAtom Clock, ∀ Q : Queue,
      Q.intervalPresentation.Holds φ ↔ Q.MaxLatency δ := by
  rintro ⟨φ, hφ⟩
  apply not_defines_validQueues_of_pos (Clock := Clock) hδ
  refine ⟨φ, ?_⟩
  intro Q
  simpa only [TimedStateSequence.holds_iff_signal, Queue.intervalPresentation_signal] using hφ Q

theorem not_defines_intervalQueues_nonStrict_of_pos [DecidableEq Clock]
    {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ φ : TPTL Phase.QueueAtom Clock, ∀ Q : Queue,
      Q.intervalPresentation.NonStrictHolds φ ↔ Q.MaxLatency δ := by
  rintro ⟨φ, hφ⟩
  apply not_defines_validQueues_nonStrict_of_pos (Clock := Clock) hδ
  refine ⟨φ, ?_⟩
  intro Q
  simpa only [TimedStateSequence.nonStrictHolds_iff_signal,
    Queue.intervalPresentation_signal] using hφ Q

/-- The nondefinability statement may quantify over all interval
presentations, rather than the particular presentation constructed above. -/
theorem not_defines_all_intervalQueues_of_pos [DecidableEq Clock]
    {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ φ : TPTL Phase.QueueAtom Clock,
      ∀ (Q : Queue) (κ : TimedStateSequence Phase.QueueAtom),
        κ.signal = Q.signal → (κ.Holds φ ↔ Q.MaxLatency δ) := by
  rintro ⟨φ, hφ⟩
  exact not_defines_intervalQueues_of_pos hδ
    ⟨φ, fun Q => hφ Q Q.intervalPresentation Q.intervalPresentation_signal⟩

theorem not_defines_all_intervalQueues_nonStrict_of_pos [DecidableEq Clock]
    {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ φ : TPTL Phase.QueueAtom Clock,
      ∀ (Q : Queue) (κ : TimedStateSequence Phase.QueueAtom),
        κ.signal = Q.signal → (κ.NonStrictHolds φ ↔ Q.MaxLatency δ) := by
  rintro ⟨φ, hφ⟩
  exact not_defines_intervalQueues_nonStrict_of_pos hδ
    ⟨φ, fun Q => hφ Q Q.intervalPresentation Q.intervalPresentation_signal⟩

/-- Any interval presentation of a TPTL-defined signal satisfies the same
formulas as the expansion of those definitions on the original intervals.
Disjoint clock names in the expansion prevent freeze from capturing the
clocks used in a definition. -/
theorem interval_explicit_definitions
    {AP Clock DefinitionClock : Type*}
    [DecidableEq Clock] [DecidableEq DefinitionClock]
    (θ : AP → TPTL Phase.QueueAtom DefinitionClock)
    (Q : Queue) (κ : TimedStateSequence AP)
    (hκ : κ.signal = TPTL.definedSignal θ Q.signal) (φ : TPTL AP Clock) :
    κ.Holds φ ↔ Q.intervalPresentation.Holds (TPTL.expandDefinitions θ φ) := by
  rw [κ.holds_iff_signal, hκ, Q.intervalPresentation.holds_iff_signal,
    Q.intervalPresentation_signal, TPTL.holds_expandDefinitions]

/-- All legal interval presentations of an explicit TPTL encoding are
covered. The hypotheses identify their native arrival/departure meaning. -/
theorem not_defines_under_interval_encoding_of_pos
    {AP Clock DefinitionClock : Type*}
    [DecidableEq Clock] [DecidableEq DefinitionClock]
    (θ : AP → TPTL Phase.QueueAtom DefinitionClock)
    (E : Queue → TimedStateSequence AP)
    (hE : ∀ Q, (E Q).signal = TPTL.definedSignal θ Q.signal)
    {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ φ : TPTL AP Clock, ∀ Q : Queue,
      (E Q).Holds φ ↔ Q.MaxLatency δ := by
  rintro ⟨φ, hφ⟩
  apply not_defines_under_tptl_encoding_of_pos (Clock := Clock) θ hδ
  refine ⟨φ, ?_⟩
  intro Q
  simpa only [TimedStateSequence.holds_iff_signal, hE Q] using hφ Q

theorem not_defines_under_interval_encoding_nonStrict_of_pos
    {AP Clock DefinitionClock : Type*}
    [DecidableEq Clock] [DecidableEq DefinitionClock]
    (θ : AP → TPTL Phase.QueueAtom DefinitionClock)
    (E : Queue → TimedStateSequence AP)
    (hE : ∀ Q, (E Q).signal = TPTL.nonStrictDefinedSignal θ Q.signal)
    {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ φ : TPTL AP Clock, ∀ Q : Queue,
      (E Q).NonStrictHolds φ ↔ Q.MaxLatency δ := by
  rintro ⟨φ, hφ⟩
  apply not_defines_under_nonStrict_tptl_encoding_of_pos (Clock := Clock) θ hδ
  refine ⟨φ, ?_⟩
  intro Q
  simpa only [TimedStateSequence.nonStrictHolds_iff_signal, hE Q] using hφ Q

end
end Temporal.TPTLQueues
