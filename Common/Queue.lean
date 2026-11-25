module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Cumulative queue counts

Arrival and departure counts include events at the queried timestamp.
Maximum latency requires every counted arrival to have a departure by its deadline.
-/

@[expose] public section

namespace Common.Queue

noncomputable section

abbrev Time := ℝ

inductive Event where
  | arrival
  | departure
  deriving DecidableEq

/-- Arrival and departure counts on the real timeline. -/
structure Trace where
  count : Event → Time → ℕ

def arrivals (w : Trace) : Time → ℕ := w.count .arrival
def departures (w : Trace) : Time → ℕ := w.count .departure

/-- A discrete clock is locally constant immediately to the right. -/
def RightStable (c : Time → ℕ) : Prop :=
  ∀ t, ∃ ε, 0 < ε ∧ ∀ u, t ≤ u → u < t + ε → c u = c t

/-- A monotone count that is constant on a sufficiently short right interval. -/
def IsClock (c : Time → ℕ) : Prop := Monotone c ∧ RightStable c

/-- Valid queue traces also never depart more packets than have arrived. -/
def ValidTrace (w : Trace) : Prop :=
  (∀ e, IsClock (w.count e)) ∧
  ∀ t, 0 ≤ t → departures w t ≤ arrivals w t

/-- The departure clock has reached packet index `n` by `deadline`. -/
def ReachesBy (d : Time → ℕ) (n : ℕ) (deadline : Time) : Prop :=
  ∃ u, 0 ≤ u ∧ u ≤ deadline ∧ n ≤ d u

/-- Every arrival counted at time t departs by time t + δ. -/
def MaxLat (w : Trace) (δ : Time) : Prop :=
  ∀ t, 0 ≤ t → ReachesBy (departures w) (arrivals w t) (t + δ)

def step (τ : Time) (amount : ℕ) (t : Time) : ℕ :=
  if τ ≤ t then amount else 0

theorem monotone_step (τ : Time) (amount : ℕ) : Monotone (step τ amount) := by
  intro x y hxy
  by_cases hx : τ ≤ x
  · have hy : τ ≤ y := le_trans hx hxy
    simp [step, hx, hy]
  · by_cases hy : τ ≤ y <;> simp [step, hx, hy]

theorem rightStable_step (τ : Time) (amount : ℕ) :
    RightStable (step τ amount) := by
  intro t
  by_cases ht : τ ≤ t
  · refine ⟨1, by norm_num, ?_⟩
    intro u htu hu
    have hut : τ ≤ u := le_trans ht htu
    simp [step, ht, hut]
  · have htt : t < τ := lt_of_not_ge ht
    refine ⟨τ - t, by linarith, ?_⟩
    intro u htu hu
    have hut : ¬ τ ≤ u := by
      intro h
      linarith
    simp [step, ht, hut]

theorem isClock_step (τ : Time) (amount : ℕ) : IsClock (step τ amount) :=
  ⟨monotone_step τ amount, rightStable_step τ amount⟩

theorem isClock_add {f g : Time → ℕ} (hf : IsClock f) (hg : IsClock g) :
    IsClock (fun t => f t + g t) := by
  constructor
  · intro x y hxy
    exact Nat.add_le_add (hf.1 hxy) (hg.1 hxy)
  · intro t
    obtain ⟨εf, hεf, hfstay⟩ := hf.2 t
    obtain ⟨εg, hεg, hgstay⟩ := hg.2 t
    refine ⟨min εf εg, lt_min hεf hεg, ?_⟩
    intro u htu hu
    have huf : u < t + εf := by
      have hm : min εf εg ≤ εf := min_le_left _ _
      linarith
    have hug : u < t + εg := by
      have hm : min εf εg ≤ εg := min_le_right _ _
      linarith
    change f u + g u = f t + g t
    rw [hfstay u htu huf, hgstay u htu hug]


end
end Common.Queue
