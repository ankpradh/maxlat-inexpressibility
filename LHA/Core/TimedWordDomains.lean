module

public import LHA.Core.CassezLarsenStopwatchAutomata

/-!
# Strict and weak timestamp domains

Exact recognition on weakly timed words implies exact recognition on the
strictly timed subset. The final theorems apply this implication to every
property whose restriction to the strict schedule family is maximum
latency.
-/

@[expose] public section

namespace LHA.Core

open LHA.Automata
open Common.Queue
open LHA.Words
open Common.Labels

noncomputable section

def WeaklyTimed (w : AbsoluteTimedWord Label) : Prop :=
  w.Pairwise fun a b => a.time ≤ b.time

def StrictlyTimed (w : AbsoluteTimedWord Label) : Prop :=
  w.Pairwise fun a b => a.time < b.time

theorem strictlyTimed_imp_weaklyTimed {w : AbsoluteTimedWord Label}
    (hw : StrictlyTimed w) : WeaklyTimed w := by
  exact hw.imp fun h => le_of_lt h

theorem strictlyTimed_set_subset_weaklyTimed :
    {w : AbsoluteTimedWord Label | StrictlyTimed w} ⊆
      {w : AbsoluteTimedWord Label | WeaklyTimed w} := by
  intro w hw
  exact strictlyTimed_imp_weaklyTimed hw

def DefinesOn
    (accepts property : AbsoluteTimedWord Label → Prop)
    (domain : AbsoluteTimedWord Label → Prop) : Prop :=
  ∀ w, domain w → (accepts w ↔ property w)

theorem definesOn_weak_imp_strict
    {accepts property : AbsoluteTimedWord Label → Prop}
    (h : DefinesOn accepts property WeaklyTimed) :
    DefinesOn accepts property StrictlyTimed := by
  intro w hw
  exact h w (strictlyTimed_imp_weaklyTimed hw)

theorem not_definesOn_strict_imp_not_definesOn_weak
    {accepts property : AbsoluteTimedWord Label → Prop}
    (h : ¬ DefinesOn accepts property StrictlyTimed) :
    ¬ DefinesOn accepts property WeaklyTimed := by
  intro hweak
  exact h (definesOn_weak_imp_strict hweak)

theorem absoluteSchedule_strict {n : ℕ} {s : Fin n → ℝ}
    (hs : StrictSchedule s) (label : QueueLabel) :
    StrictlyTimed (absoluteSchedule s label) := by
  rw [StrictlyTimed, absoluteSchedule, List.pairwise_ofFn]
  intro i j hij
  exact hs hij

theorem absoluteQueueWord_strict {n : ℕ} {arr dep : Fin n → ℝ}
    (harr : StrictSchedule arr) (hdep : StrictSchedule dep)
    (hcross : ∀ i j, arr i < dep j) :
    StrictlyTimed (absoluteQueueWord arr dep) := by
  rw [StrictlyTimed, absoluteQueueWord, List.pairwise_append]
  refine ⟨absoluteSchedule_strict harr QueueLabel.arrival,
    absoluteSchedule_strict hdep QueueLabel.departure, ?_⟩
  intro a ha d hd
  simp only [absoluteSchedule, List.mem_ofFn] at ha hd
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hd
  exact hcross i j

def queueLabelEvent : QueueLabel → Event
  | .arrival => .arrival
  | .departure => .departure

def absoluteQueueCumulative
    (w : AbsoluteTimedWord QueueLabel) (event : Event) (t : ℝ) : ℕ :=
  (w.map fun a =>
    if queueLabelEvent a.label = event ∧ a.time ≤ t then 1 else 0).sum

def absoluteQueueTrace (w : AbsoluteTimedWord QueueLabel) : Trace where
  count := absoluteQueueCumulative w

def AbsoluteWordMaxLat (δ : ℝ) (w : AbsoluteTimedWord QueueLabel) : Prop :=
  MaxLat (absoluteQueueTrace w) δ

theorem absoluteQueueTrace_queueWord {n : ℕ}
    (arr dep : Fin n → ℝ) :
    absoluteQueueTrace (absoluteQueueWord arr dep) =
      scheduleTrace arr dep := by
  apply congrArg Trace.mk
  funext event t
  cases event <;>
    simp [absoluteQueueCumulative, absoluteQueueWord,
      absoluteSchedule, scheduleCount, queueLabelEvent,
      List.map_ofFn, List.sum_ofFn]

/-- A property on complete queue words agrees with maximum latency on
the strict arrival--departure schedules used by the separation proof. -/
def AgreesWithStrictScheduleMaxLat
    (property : AbsoluteTimedWord QueueLabel → Prop) (δ : ℝ) : Prop :=
  ∀ n (arr dep : Fin n → ℝ),
    StrictSchedule arr → StrictSchedule dep →
    (∀ i, 0 ≤ arr i) → (∀ i, 0 ≤ dep i) →
    (∀ i j, arr i < dep j) →
    (property (absoluteQueueWord arr dep) ↔
      MaxLat (scheduleTrace arr dep) δ)

theorem absoluteWordMaxLat_agrees_with_schedules (δ : ℝ) :
    AgreesWithStrictScheduleMaxLat (AbsoluteWordMaxLat δ) δ := by
  intro n arr dep harr hdep harr0 hdep0 hcross
  rw [AbsoluteWordMaxLat, absoluteQueueTrace_queueWord]

theorem definesOn_strict_implies_schedule_definition
    {accepts property : AbsoluteTimedWord QueueLabel → Prop} {δ : ℝ}
    (hdefines : DefinesOn accepts property StrictlyTimed)
    (hagrees : AgreesWithStrictScheduleMaxLat property δ) :
    ∀ n (arr dep : Fin n → ℝ),
      StrictSchedule arr → StrictSchedule dep →
      (∀ i, 0 ≤ arr i) → (∀ i, 0 ≤ dep i) →
      (∀ i j, arr i < dep j) →
      (accepts (absoluteQueueWord arr dep) ↔
        MaxLat (scheduleTrace arr dep) δ) := by
  intro n arr dep harr hdep harr0 hdep0 hcross
  exact (hdefines _ (absoluteQueueWord_strict harr hdep hcross)).trans
    (hagrees n arr dep harr hdep harr0 hdep0 hcross)

theorem polyhedralLHA_not_defines_strictMaxLatProperty {d : ℕ}
    [Countable EdgeId]
    (A : LinearHybridAutomaton Loc (Fin d) QueueLabel EdgeId)
    (hinvariant : ∀ q, PolyhedralConstraint (A.invariant q))
    (property : AbsoluteTimedWord QueueLabel → Prop)
    (δ : ℝ) (hδ : 0 < δ)
    (hagrees : AgreesWithStrictScheduleMaxLat property δ) :
    ¬ DefinesOn (LHAAcceptsObserved A) property StrictlyTimed := by
  intro hdefines
  apply polyhedralLHA_not_defines_fixedMaxLat A hinvariant δ hδ
  exact definesOn_strict_implies_schedule_definition hdefines hagrees

theorem polyhedralLHA_not_defines_weakMaxLatProperty {d : ℕ}
    [Countable EdgeId]
    (A : LinearHybridAutomaton Loc (Fin d) QueueLabel EdgeId)
    (hinvariant : ∀ q, PolyhedralConstraint (A.invariant q))
    (property : AbsoluteTimedWord QueueLabel → Prop)
    (δ : ℝ) (hδ : 0 < δ)
    (hagrees : AgreesWithStrictScheduleMaxLat property δ) :
    ¬ DefinesOn (LHAAcceptsObserved A) property WeaklyTimed := by
  exact not_definesOn_strict_imp_not_definesOn_weak
    (polyhedralLHA_not_defines_strictMaxLatProperty
      A hinvariant property δ hδ hagrees)

theorem standardSWA_not_defines_strictMaxLatProperty {d : ℕ}
    [Countable EdgeId]
    (A : StopwatchAutomaton Loc (Fin d) QueueLabel EdgeId)
    (hinvariant : ∀ q, StandardLocationInvariant (A.invariant q))
    (property : AbsoluteTimedWord QueueLabel → Prop)
    (δ : ℝ) (hδ : 0 < δ)
    (hagrees : AgreesWithStrictScheduleMaxLat property δ) :
    ¬ DefinesOn (SWAAcceptsObserved A) property StrictlyTimed := by
  intro hdefines
  apply standardSWA_not_defines_fixedMaxLat A hinvariant δ hδ
  exact definesOn_strict_implies_schedule_definition hdefines hagrees

theorem standardSWA_not_defines_weakMaxLatProperty {d : ℕ}
    [Countable EdgeId]
    (A : StopwatchAutomaton Loc (Fin d) QueueLabel EdgeId)
    (hinvariant : ∀ q, StandardLocationInvariant (A.invariant q))
    (property : AbsoluteTimedWord QueueLabel → Prop)
    (δ : ℝ) (hδ : 0 < δ)
    (hagrees : AgreesWithStrictScheduleMaxLat property δ) :
    ¬ DefinesOn (SWAAcceptsObserved A) property WeaklyTimed := by
  exact not_definesOn_strict_imp_not_definesOn_weak
    (standardSWA_not_defines_strictMaxLatProperty
      A hinvariant property δ hδ hagrees)

def TAAcceptsObserved
    (A : TimedAutomaton Loc Clock Label EdgeId)
    (w : AbsoluteTimedWord Label) : Prop :=
  ∃ timed, absoluteOfTimedFrom 0 timed = w ∧ TAAccepts A timed

theorem taAcceptsObserved_iff_swa
    [Fintype Clock] [DecidableEq Clock]
    (A : TimedAutomaton Loc Clock Label EdgeId)
    (w : AbsoluteTimedWord Label) :
    TAAcceptsObserved A w ↔ SWAAcceptsObserved A.toStopwatch w := by
  constructor
  · rintro ⟨timed, habsolute, haccepts⟩
    exact ⟨timed, habsolute, (taAccepts_toStopwatch A timed).mpr haccepts⟩
  · rintro ⟨timed, habsolute, haccepts⟩
    exact ⟨timed, habsolute, (taAccepts_toStopwatch A timed).mp haccepts⟩

theorem timedAutomaton_not_defines_strictMaxLatProperty {d : ℕ}
    [Countable EdgeId]
    (A : TimedAutomaton Loc (Fin d) QueueLabel EdgeId)
    (hinvariant : ∀ q, StandardLocationInvariant (A.invariant q))
    (property : AbsoluteTimedWord QueueLabel → Prop)
    (δ : ℝ) (hδ : 0 < δ)
    (hagrees : AgreesWithStrictScheduleMaxLat property δ) :
    ¬ DefinesOn (TAAcceptsObserved A) property StrictlyTimed := by
  intro hdefines
  apply standardSWA_not_defines_strictMaxLatProperty
    A.toStopwatch hinvariant property δ hδ hagrees
  intro w hw
  exact (taAcceptsObserved_iff_swa A w).symm.trans (hdefines w hw)

theorem timedAutomaton_not_defines_weakMaxLatProperty {d : ℕ}
    [Countable EdgeId]
    (A : TimedAutomaton Loc (Fin d) QueueLabel EdgeId)
    (hinvariant : ∀ q, StandardLocationInvariant (A.invariant q))
    (property : AbsoluteTimedWord QueueLabel → Prop)
    (δ : ℝ) (hδ : 0 < δ)
    (hagrees : AgreesWithStrictScheduleMaxLat property δ) :
    ¬ DefinesOn (TAAcceptsObserved A) property WeaklyTimed := by
  exact not_definesOn_strict_imp_not_definesOn_weak
    (timedAutomaton_not_defines_strictMaxLatProperty
      A hinvariant property δ hδ hagrees)

theorem cassezLarsenSWA_not_defines_strictMaxLatProperty {d : ℕ}
    [Countable EdgeId]
    (A : CassezLarsenStopwatchAutomaton Loc (Fin d) QueueLabel EdgeId)
    (hinvariant : ∀ q, StandardLocationInvariant (A.invariant q))
    (property : AbsoluteTimedWord QueueLabel → Prop)
    (δ : ℝ) (hδ : 0 < δ)
    (hagrees : AgreesWithStrictScheduleMaxLat property δ) :
    ¬ DefinesOn (CLSWAAcceptsObserved A) property StrictlyTimed := by
  intro hdefines
  apply cassezLarsenSWA_not_defines_fixedMaxLat A hinvariant δ hδ
  exact definesOn_strict_implies_schedule_definition hdefines hagrees

theorem cassezLarsenSWA_not_defines_weakMaxLatProperty {d : ℕ}
    [Countable EdgeId]
    (A : CassezLarsenStopwatchAutomaton Loc (Fin d) QueueLabel EdgeId)
    (hinvariant : ∀ q, StandardLocationInvariant (A.invariant q))
    (property : AbsoluteTimedWord QueueLabel → Prop)
    (δ : ℝ) (hδ : 0 < δ)
    (hagrees : AgreesWithStrictScheduleMaxLat property δ) :
    ¬ DefinesOn (CLSWAAcceptsObserved A) property WeaklyTimed := by
  exact not_definesOn_strict_imp_not_definesOn_weak
    (cassezLarsenSWA_not_defines_strictMaxLatProperty
      A hinvariant property δ hδ hagrees)

theorem polyhedralLHA_not_defines_strictMaxLat {d : ℕ}
    [Countable EdgeId]
    (A : LinearHybridAutomaton Loc (Fin d) QueueLabel EdgeId)
    (hinvariant : ∀ q, PolyhedralConstraint (A.invariant q))
    (δ : ℝ) (hδ : 0 < δ) :
    ¬ DefinesOn (LHAAcceptsObserved A) (AbsoluteWordMaxLat δ)
      StrictlyTimed :=
  polyhedralLHA_not_defines_strictMaxLatProperty A hinvariant
    (AbsoluteWordMaxLat δ) δ hδ
    (absoluteWordMaxLat_agrees_with_schedules δ)

theorem polyhedralLHA_not_defines_weakMaxLat {d : ℕ}
    [Countable EdgeId]
    (A : LinearHybridAutomaton Loc (Fin d) QueueLabel EdgeId)
    (hinvariant : ∀ q, PolyhedralConstraint (A.invariant q))
    (δ : ℝ) (hδ : 0 < δ) :
    ¬ DefinesOn (LHAAcceptsObserved A) (AbsoluteWordMaxLat δ)
      WeaklyTimed :=
  polyhedralLHA_not_defines_weakMaxLatProperty A hinvariant
    (AbsoluteWordMaxLat δ) δ hδ
    (absoluteWordMaxLat_agrees_with_schedules δ)

theorem standardSWA_not_defines_strictMaxLat {d : ℕ}
    [Countable EdgeId]
    (A : StopwatchAutomaton Loc (Fin d) QueueLabel EdgeId)
    (hinvariant : ∀ q, StandardLocationInvariant (A.invariant q))
    (δ : ℝ) (hδ : 0 < δ) :
    ¬ DefinesOn (SWAAcceptsObserved A) (AbsoluteWordMaxLat δ)
      StrictlyTimed :=
  standardSWA_not_defines_strictMaxLatProperty A hinvariant
    (AbsoluteWordMaxLat δ) δ hδ
    (absoluteWordMaxLat_agrees_with_schedules δ)

theorem standardSWA_not_defines_weakMaxLat {d : ℕ}
    [Countable EdgeId]
    (A : StopwatchAutomaton Loc (Fin d) QueueLabel EdgeId)
    (hinvariant : ∀ q, StandardLocationInvariant (A.invariant q))
    (δ : ℝ) (hδ : 0 < δ) :
    ¬ DefinesOn (SWAAcceptsObserved A) (AbsoluteWordMaxLat δ)
      WeaklyTimed :=
  standardSWA_not_defines_weakMaxLatProperty A hinvariant
    (AbsoluteWordMaxLat δ) δ hδ
    (absoluteWordMaxLat_agrees_with_schedules δ)

theorem timedAutomaton_not_defines_strictMaxLat {d : ℕ}
    [Countable EdgeId]
    (A : TimedAutomaton Loc (Fin d) QueueLabel EdgeId)
    (hinvariant : ∀ q, StandardLocationInvariant (A.invariant q))
    (δ : ℝ) (hδ : 0 < δ) :
    ¬ DefinesOn (TAAcceptsObserved A) (AbsoluteWordMaxLat δ)
      StrictlyTimed :=
  timedAutomaton_not_defines_strictMaxLatProperty A hinvariant
    (AbsoluteWordMaxLat δ) δ hδ
    (absoluteWordMaxLat_agrees_with_schedules δ)

theorem timedAutomaton_not_defines_weakMaxLat {d : ℕ}
    [Countable EdgeId]
    (A : TimedAutomaton Loc (Fin d) QueueLabel EdgeId)
    (hinvariant : ∀ q, StandardLocationInvariant (A.invariant q))
    (δ : ℝ) (hδ : 0 < δ) :
    ¬ DefinesOn (TAAcceptsObserved A) (AbsoluteWordMaxLat δ)
      WeaklyTimed :=
  timedAutomaton_not_defines_weakMaxLatProperty A hinvariant
    (AbsoluteWordMaxLat δ) δ hδ
    (absoluteWordMaxLat_agrees_with_schedules δ)

theorem cassezLarsenSWA_not_defines_strictMaxLat {d : ℕ}
    [Countable EdgeId]
    (A : CassezLarsenStopwatchAutomaton Loc (Fin d) QueueLabel EdgeId)
    (hinvariant : ∀ q, StandardLocationInvariant (A.invariant q))
    (δ : ℝ) (hδ : 0 < δ) :
    ¬ DefinesOn (CLSWAAcceptsObserved A) (AbsoluteWordMaxLat δ)
      StrictlyTimed :=
  cassezLarsenSWA_not_defines_strictMaxLatProperty A hinvariant
    (AbsoluteWordMaxLat δ) δ hδ
    (absoluteWordMaxLat_agrees_with_schedules δ)

theorem cassezLarsenSWA_not_defines_weakMaxLat {d : ℕ}
    [Countable EdgeId]
    (A : CassezLarsenStopwatchAutomaton Loc (Fin d) QueueLabel EdgeId)
    (hinvariant : ∀ q, StandardLocationInvariant (A.invariant q))
    (δ : ℝ) (hδ : 0 < δ) :
    ¬ DefinesOn (CLSWAAcceptsObserved A) (AbsoluteWordMaxLat δ)
      WeaklyTimed :=
  cassezLarsenSWA_not_defines_weakMaxLatProperty A hinvariant
    (AbsoluteWordMaxLat δ) δ hδ
    (absoluteWordMaxLat_agrees_with_schedules δ)

end

end LHA.Core
