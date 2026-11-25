module

public import LHA.Core.LinearHybridAutomata
public import LHA.Core.ParameterSpace
public import LHA.Words.ScheduleTrace
public import Mathlib.Data.List.OfFn

/-!
# The continuation recognizer induced by a linear hybrid automaton

The observed clock is included in the intermediate configuration because
silent transitions in observable locations may occur between two visible
events.  The append theorem for observed runs then gives the continuation
semantics required by the strict fooling argument.
-/

@[expose] public section

namespace LHA.Core

open Common.Queue
open LHA.Automata
open Common.Labels
open LHA.Words

noncomputable section

def absoluteSchedule {n : ℕ} (s : Fin n → ℝ) (label : QueueLabel) :
    AbsoluteTimedWord QueueLabel :=
  List.ofFn fun i => ⟨s i, label⟩

def absoluteQueueWord {n : ℕ} (arr dep : Fin n → ℝ) :
    AbsoluteTimedWord QueueLabel :=
  absoluteSchedule arr .arrival ++ absoluteSchedule dep .departure

def DefinesStrictScheduleMaxLat [Fintype Var]
    (A : LinearHybridAutomaton Loc Var QueueLabel EdgeId) (δ : ℝ) : Prop :=
  ∀ n (arr dep : Fin n → ℝ),
    StrictSchedule arr → StrictSchedule dep →
    (∀ i, 0 ≤ arr i) → (∀ i, 0 ≤ dep i) →
    (∀ i j, arr i < dep j) →
    (LHAAcceptsObserved A (absoluteQueueWord arr dep) ↔
      MaxLat (scheduleTrace arr dep) δ)

abbrev ObservedConfig (Loc Var : Type) := LHAConfig Loc Var × ℝ

def lhaContinuationRecognizer [Fintype Var]
    (A : LinearHybridAutomaton Loc Var QueueLabel EdgeId)
    (m : ℕ) (hdefines : DefinesStrictScheduleMaxLat A (pairedLatency m)) :
    NondeterministicContinuationRecognizer (ObservedConfig Loc Var)
      (Fintype.card (PairIndex m) + 1)
      (pairedEndTime m) (pairedLatency m) where
  reachable p :=
    {ct | LHAObservedRuns A ⟨A.initial, lhaZeroValuation⟩ 0
      (absoluteSchedule p.times .arrival) ct.1 ct.2}
  acceptsFrom ct dep :=
    ∃ final tFinal,
      LHAObservedRuns A ct.1 ct.2
        (absoluteSchedule dep .departure) final tFinal ∧
        A.accepting final.location
  exact := by
    intro p dep hdepStrict hdepAfter
    have hδ := pairedLatency_nonnegative m
    have harr0 : ∀ i, 0 ≤ p.times i := p.nonnegative
    have hdep0 : ∀ i, 0 ≤ dep i := by
      intro i
      have hT : (0 : ℝ) ≤ pairedEndTime m :=
        le_trans (p.nonnegative 0) (p.beforeEnd 0)
      exact le_trans hT (hdepAfter i).le
    have hcross : ∀ i j, p.times i < dep j := by
      intro i j
      exact lt_of_le_of_lt (p.beforeEnd i) (hdepAfter j)
    have hlang := hdefines _ p.times dep p.strict hdepStrict
      harr0 hdep0 hcross
    constructor
    · rintro ⟨⟨cMid, tMid⟩, hprefix,
        final, tFinal, hsuffix, haccept⟩
      have hrun :
          LHAObservedRuns A ⟨A.initial, lhaZeroValuation⟩ 0
            (absoluteQueueWord p.times dep) final tFinal := by
        exact observedRuns_trans A hprefix hsuffix
      have hmax : MaxLat (scheduleTrace p.times dep) (pairedLatency m) :=
        hlang.mp ⟨final, tFinal, hrun, haccept⟩
      exact (scheduleTrace_maxLat_iff hδ harr0 p.strict hdepStrict).mp hmax
    · intro hdeadline
      have hmax : MaxLat (scheduleTrace p.times dep) (pairedLatency m) :=
        (scheduleTrace_maxLat_iff hδ harr0 p.strict hdepStrict).mpr hdeadline
      obtain ⟨final, tFinal, hrun, haccept⟩ := hlang.mpr hmax
      obtain ⟨cMid, tMid, hprefix, hsuffix⟩ :=
        (observedRuns_append A).mp hrun
      exact ⟨⟨cMid, tMid⟩, hprefix,
        final, tFinal, hsuffix, haccept⟩

end

end LHA.Core
