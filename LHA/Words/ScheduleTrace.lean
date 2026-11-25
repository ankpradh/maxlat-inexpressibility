module

public import LHA.Words.TimedFoolingFamily
public import LHA.Core.ShiftedCharacterization
public import Common.QueueSchedules

/-!
# Arrival and departure schedules as cumulative counts

This file connects the strict schedule formulation to the cumulative-count
semantics of `MaxLat`.
-/

@[expose] public section

namespace LHA.Words

open Common.Queue

noncomputable section

/-- This definition has the same body as `Common.QueueSchedules.scheduleCount`,
so the lemmas below follow from the lemmas proved there. -/
def scheduleCount {n : ℕ} (s : Fin n → ℝ) (t : ℝ) : ℕ :=
  (Finset.univ.filter fun i => s i ≤ t).card

def scheduleTrace {n : ℕ} (arr dep : Fin n → ℝ) : Trace where
  count
    | .arrival => scheduleCount arr
    | .departure => scheduleCount dep

theorem card_le_index (i : Fin n) :
    (Finset.univ.filter fun j : Fin n => j ≤ i).card = i.val + 1 :=
  Common.QueueSchedules.card_le_index i

theorem card_lt_index (i : Fin n) :
    (Finset.univ.filter fun j : Fin n => j < i).card = i.val :=
  Common.QueueSchedules.card_lt_index i

theorem strictSchedule_monotone {n : ℕ} {s : Fin n → ℝ}
    (hstrict : StrictSchedule s) : Monotone s :=
  StrictMono.monotone hstrict

theorem scheduleCount_monotone {n : ℕ} (s : Fin n → ℝ) :
    Monotone (scheduleCount s) :=
  Common.QueueSchedules.scheduleCount_monotone s

theorem deadlineBound_implies_count_bound {n : ℕ}
    {arr dep : Fin n → ℝ} {δ t : ℝ}
    (hdeadline : DeadlineBound arr dep δ) :
    scheduleCount arr t ≤ scheduleCount dep (t + δ) :=
  Common.QueueSchedules.deadlineBound_implies_count_bound hdeadline

theorem arrival_count_at_index {n : ℕ} {arr : Fin n → ℝ}
    (hstrict : StrictSchedule arr) (i : Fin n) :
    i.val + 1 ≤ scheduleCount arr (arr i) :=
  Common.QueueSchedules.arrival_count_at_index hstrict i

theorem departure_count_before_index {n : ℕ} {dep : Fin n → ℝ}
    (hstrict : StrictSchedule dep) (i : Fin n) {t : ℝ}
    (hlate : t < dep i) :
    scheduleCount dep t ≤ i.val :=
  Common.QueueSchedules.departure_count_before_index hstrict i hlate

/-- On equally ranked strict arrival and departure schedules, the cumulative
count definition of maximum latency is exactly the coordinatewise deadline
condition. -/
theorem scheduleTrace_maxLat_iff {n : ℕ} {arr dep : Fin n → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (harr0 : ∀ i, 0 ≤ arr i)
    (harr : StrictSchedule arr) (hdep : StrictSchedule dep) :
    MaxLat (scheduleTrace arr dep) δ ↔ DeadlineBound arr dep δ := by
  have hmono : Monotone (departures (scheduleTrace arr dep)) := by
    simpa [departures, scheduleTrace] using scheduleCount_monotone dep
  rw [LHA.Core.maxLat_iff_shifted_count hδ hmono]
  constructor
  · intro h i
    by_contra hdeadline
    have hcount := h (arr i) (harr0 i)
    have harrCount := arrival_count_at_index harr i
    have hdepCount := departure_count_before_index hdep i
      (show arr i + δ < dep i by linarith)
    simp only [arrivals, departures, scheduleTrace] at hcount
    omega
  · intro h t _
    simp only [arrivals, departures, scheduleTrace]
    exact deadlineBound_implies_count_bound h

/-- The common suffix from `legal_distinguishing_suffix` separates the two prefixes
under `MaxLat`, using `scheduleTrace_maxLat_iff` to convert the deadline separation. -/
theorem strict_schedules_have_maxLat_distinguishing_suffix {n : ℕ}
    {left right : Fin n → ℝ} {T δ : ℝ}
    (hδ : 0 ≤ δ) (hleft0 : ∀ i, 0 ≤ left i)
    (hright0 : ∀ i, 0 ≤ right i) (hne : left ≠ right)
    (hleftStrict : StrictSchedule left)
    (hrightStrict : StrictSchedule right)
    (hleftWindow : ∀ i, T - δ < left i)
    (hrightWindow : ∀ i, T - δ < right i) :
    (∃ dep,
        StrictSchedule dep ∧ After T dep ∧
          MaxLat (scheduleTrace left dep) δ ∧
            ¬ MaxLat (scheduleTrace right dep) δ) ∨
      (∃ dep,
        StrictSchedule dep ∧ After T dep ∧
          MaxLat (scheduleTrace right dep) δ ∧
            ¬ MaxLat (scheduleTrace left dep) δ) := by
  obtain hsep | hsep := legal_distinguishing_suffix hne hleftStrict
    hrightStrict hleftWindow hrightWindow
  · left
    obtain ⟨dep, hdep, hafter, hleft, hright⟩ := hsep
    refine ⟨dep, hdep, hafter,
      (scheduleTrace_maxLat_iff hδ hleft0 hleftStrict hdep).2 hleft, ?_⟩
    exact fun h => hright
      ((scheduleTrace_maxLat_iff hδ hright0 hrightStrict hdep).1 h)
  · right
    obtain ⟨dep, hdep, hafter, hright, hleft⟩ := hsep
    refine ⟨dep, hdep, hafter,
      (scheduleTrace_maxLat_iff hδ hright0 hrightStrict hdep).2 hright, ?_⟩
    exact fun h => hleft
      ((scheduleTrace_maxLat_iff hδ hleft0 hleftStrict hdep).1 h)

end

end LHA.Words
