module

public import STL.Intervals.Rational.Grid
public import STL.WordSchedules

/-! Four serialized bursts, each with unit increments and strict timestamps.
The position within a burst is a colored finite order, completed by real gaps. -/

@[expose] public section

namespace STL.RationalIntervals

noncomputable section

open STL.WordSchedules

def eventPhase (j : Fin 5) (m : ℕ) (i : Fin m) : Phase :=
  phaseOf j (STL.CountBlocks.tick m i)

def burst (T : ℝ) (cell : ℕ) (j : Fin 5) (m : ℕ) (e : Common.Queue.Event) : Word :=
  events (fun i => stamp T cell (eventPhase j m i)) e

theorem stamp_lt_of_cell_lt {T : ℝ} (hT : 0 < T) {n m : ℕ} (hnm : n < m)
    (p q : Phase) : stamp T n p < stamp T m q := by
  have hc : (n : ℝ) + 1 ≤ m := by exact_mod_cast (show n + 1 ≤ m by omega)
  have hp := (stamp_bounds hT n p).2
  have hq := (stamp_bounds hT m q).1
  nlinarith

theorem eventPhase_strictMono (j : Fin 5) (m : ℕ) :
    StrictMono (fun i : Fin m => coord (eventPhase j m i)) := by
  intro i i' hii'
  have h := STL.CountBlocks.tick_strictMono m hii'
  change (STL.CountBlocks.tick m i : ℝ) < (STL.CountBlocks.tick m i' : ℝ) at h
  simp only [coord, eventPhase, phaseOf_index, phaseOf_local]
  linarith

theorem burst_strictTimed {T : ℝ} (hT : 0 < T) (cell : ℕ) (j : Fin 5)
    (m : ℕ) (e : Common.Queue.Event) : STL.StrictTimed (burst T cell j m e) := by
  constructor
  · intro q hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    exact stamp_nonneg hT cell _
  · simp only [burst, events, List.pairwise_ofFn]
    intro i i' hii'
    dsimp [stamp]
    apply mul_lt_mul_of_pos_right _ hT
    have := eventPhase_strictMono j m hii'
    linarith

@[simp] theorem count_burst_other (T : ℝ) (cell : ℕ) (j : Fin 5) (m : ℕ)
    {e e' : Common.Queue.Event} (he : e' ≠ e) (t : ℝ) :
    count (burst T cell j m e') e t = 0 := by simp [burst, he]

theorem count_burst_le (T : ℝ) (cell : ℕ) (j : Fin 5) (m : ℕ)
    (e : Common.Queue.Event) (t : ℝ) : count (burst T cell j m e) e t ≤ m := by
  simp only [burst, count_events, ite_true, Common.QueueSchedules.scheduleCount]
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

theorem count_burst_before {T : ℝ} (hT : 0 < T) (cell : ℕ) (j : Fin 5) (m : ℕ)
    (e : Common.Queue.Event) {t : ℝ} (ht : t < (cell : ℝ) * T) :
    count (burst T cell j m e) e t = 0 := by
  have hn (i : Fin m) : ¬ stamp T cell (eventPhase j m i) ≤ t := by
    have := (stamp_bounds hT cell (eventPhase j m i)).1
    linarith
  simp [burst, Common.QueueSchedules.scheduleCount, hn]

theorem count_burst_after {T : ℝ} (hT : 0 < T) (cell : ℕ) (j : Fin 5) (m : ℕ)
    (e : Common.Queue.Event) {t : ℝ} (ht : ((cell : ℝ) + 1) * T ≤ t) :
    count (burst T cell j m e) e t = m := by
  have hn (i : Fin m) : stamp T cell (eventPhase j m i) ≤ t := by
    exact ((stamp_bounds hT cell _).2).le.trans ht
  simp [burst, Common.QueueSchedules.scheduleCount, hn]

def progress (m : ℕ) (j : Fin 5) (p : Phase) : ℕ :=
  if phaseIndex p < j.val then 0 else if j.val < phaseIndex p then m
  else STL.CountBlocks.steps m (phaseLocal p)

def burstCount (m cell : ℕ) (j : Fin 5) (n : ℕ) (p : Phase) : ℕ :=
  if cell < n then m else if n < cell then 0 else progress m j p

theorem count_burst_stamp {T : ℝ} (hT : 0 < T) (cell : ℕ) (j : Fin 5)
    (m n : ℕ) (e : Common.Queue.Event) (p : Phase) :
    count (burst T cell j m e) e (stamp T n p) = burstCount m cell j n p := by
  simp only [burst, count_events, ite_true]
  by_cases hcn : cell < n
  · have hall (i : Fin m) : stamp T cell (eventPhase j m i) ≤ stamp T n p :=
      (stamp_lt_of_cell_lt hT hcn _ _).le
    simp [Common.QueueSchedules.scheduleCount, hall, burstCount, hcn]
  by_cases hnc : n < cell
  · have hnone (i : Fin m) : ¬ stamp T cell (eventPhase j m i) ≤ stamp T n p :=
      not_le_of_gt (stamp_lt_of_cell_lt hT hnc _ _)
    simp [Common.QueueSchedules.scheduleCount, hnone, burstCount, hcn, hnc]
  have hcell : n = cell := by omega
  subst n
  simp only [burstCount, lt_self_iff_false, ite_false, progress]
  by_cases hpj : phaseIndex p < j.val
  · have hnone (i : Fin m) : ¬ stamp T cell (eventPhase j m i) ≤ stamp T cell p := by
      have hi : (phaseIndex p : ℝ) + 1 ≤ j.val := by exact_mod_cast hpj
      have hx := (phaseLocal p).2.2
      have hy := (STL.CountBlocks.tick m i).2.1
      simp only [stamp, coord, eventPhase, phaseOf_index, phaseOf_local]
      nlinarith
    simp [Common.QueueSchedules.scheduleCount, hnone, hpj]
  by_cases hjp : j.val < phaseIndex p
  · have hall (i : Fin m) : stamp T cell (eventPhase j m i) ≤ stamp T cell p := by
      have hi : (j.val : ℝ) + 1 ≤ phaseIndex p := by exact_mod_cast hjp
      have hx := (phaseLocal p).2.1
      have hy := (STL.CountBlocks.tick m i).2.2
      simp only [stamp, coord, eventPhase, phaseOf_index, phaseOf_local]
      nlinarith
    simp [Common.QueueSchedules.scheduleCount, hall, hpj, hjp]
  have heq : phaseIndex p = j.val := by omega
  have htest (i : Fin m) : stamp T cell (eventPhase j m i) ≤ stamp T cell p ↔
      i.val < STL.CountBlocks.steps m (phaseLocal p) := by
    rw [STL.CountBlocks.lt_steps_iff]
    simp only [stamp, mul_le_mul_iff_left₀ hT, add_le_add_iff_left, coord,
      eventPhase, phaseOf_index, phaseOf_local, heq, div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 5),
      add_le_add_iff_left]
  simp only [Common.QueueSchedules.scheduleCount, htest, hpj, hjp, ite_false]
  rw [Fin.card_filter_val_lt, min_eq_right (STL.CountBlocks.steps_le m (phaseLocal p))]

structure Cells where
  a₁ : ℕ
  a₂ : ℕ
  d₁ : ℕ
  d₂ : ℕ
  ha : a₁ < a₂
  had : a₂ < d₁
  hd : d₁ < d₂

def queue (T : ℝ) (C : Cells) (N k d : ℕ) : Word :=
  (burst T C.a₁ 1 k .arrival ++ burst T C.a₂ 2 (N - k) .arrival) ++
  (burst T C.d₁ 3 d .departure ++ burst T C.d₂ 4 (N - d) .departure)

@[simp] theorem count_queue_arrival (T : ℝ) (C : Cells) (N k d : ℕ) (t : ℝ) :
    count (queue T C N k d) .arrival t =
      count (burst T C.a₁ 1 k .arrival) .arrival t +
      count (burst T C.a₂ 2 (N - k) .arrival) .arrival t := by
  simp [queue, burst]

@[simp] theorem count_queue_departure (T : ℝ) (C : Cells) (N k d : ℕ) (t : ℝ) :
    count (queue T C N k d) .departure t =
      count (burst T C.d₁ 3 d .departure) .departure t +
      count (burst T C.d₂ 4 (N - d) .departure) .departure t := by
  simp [queue, burst]

end

end STL.RationalIntervals
