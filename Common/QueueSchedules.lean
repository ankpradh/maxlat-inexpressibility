module

public import Common.Queue
public import Mathlib.Data.Finset.Fin
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Fintype.Fin

/-!
# Cumulative counts of finite schedules

`scheduleCount s t` is the number of events of the schedule `s` at or before
time `t`. For a strictly increasing schedule, this count relates each event
time to its index. Coordinatewise departure deadlines bound each arrival count
by the departure count `δ` time units later.
-/

@[expose] public section

namespace Common.QueueSchedules

noncomputable section

def scheduleCount {n : ℕ} (s : Fin n → ℝ) (t : ℝ) : ℕ :=
  (Finset.univ.filter fun i => s i ≤ t).card

theorem card_le_index (i : Fin n) :
    (Finset.univ.filter fun j : Fin n => j ≤ i).card = i.val + 1 := by
  rw [show (Finset.univ.filter fun j : Fin n => j ≤ i) = Finset.Iic i by
    ext j
    simp]
  exact Fin.card_Iic i

theorem card_lt_index (i : Fin n) :
    (Finset.univ.filter fun j : Fin n => j < i).card = i.val := by
  rw [show (Finset.univ.filter fun j : Fin n => j < i) = Finset.Iio i by
    ext j
    simp]
  exact Fin.card_Iio i

theorem scheduleCount_monotone {n : ℕ} (s : Fin n → ℝ) :
    Monotone (scheduleCount s) := by
  intro t u htu
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.trans htu

theorem deadlineBound_implies_count_bound {n : ℕ}
    {arr dep : Fin n → ℝ} {δ t : ℝ}
    (hdeadline : ∀ i, dep i ≤ arr i + δ) :
    scheduleCount arr t ≤ scheduleCount dep (t + δ) := by
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact (hdeadline i).trans (by
    simpa [add_comm] using add_le_add_right hi δ)

theorem arrival_count_at_index {n : ℕ} {arr : Fin n → ℝ}
    (hstrict : StrictMono arr) (i : Fin n) :
    i.val + 1 ≤ scheduleCount arr (arr i) := by
  rw [← card_le_index i]
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hstrict.monotone hj

theorem departure_count_before_index {n : ℕ} {dep : Fin n → ℝ}
    (hstrict : StrictMono dep) (i : Fin n) {t : ℝ}
    (hlate : t < dep i) :
    scheduleCount dep t ≤ i.val := by
  rw [← card_lt_index i]
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_contra hji
  have hij : i ≤ j := le_of_not_gt hji
  have := hstrict.monotone hij
  linarith

end

end Common.QueueSchedules
