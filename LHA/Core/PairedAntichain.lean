module

public import LHA.Core.StrictFoolingRelation
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Bool.Basic

/-!
# A high-dimensional antichain of strict arrival schedules

Each real parameter controls two arrival times in opposite directions.  The
large fixed gaps between consecutive ranks preserve strict ordering.  Hence
two distinct parameter vectors give crossing schedules, while the parameter
space retains one independent real coordinate per pair.
-/

@[expose] public section

namespace LHA.Core

open LHA.Words

noncomputable section

abbrev PairIndex (m : ℕ) := Fin m × Bool

noncomputable def pairEquiv (m : ℕ) :
    PairIndex m ≃ Fin (Fintype.card (PairIndex m)) :=
  Fintype.equivFin (PairIndex m)

def OpenParameterCube {m : ℕ} (p : Fin m → ℝ) : Prop :=
  ∀ i, -1 < p i ∧ p i < 1

def pairPerturbation {m : ℕ} (p : Fin m → ℝ) (z : PairIndex m) : ℝ :=
  if z.2 then p z.1 / 4 else -(p z.1) / 4

def pairedSchedule {m : ℕ} (p : Fin m → ℝ) :
    Fin (Fintype.card (PairIndex m)) → ℝ :=
  fun k => 2 * (k.val : ℝ) + 1 +
    pairPerturbation p ((pairEquiv m).symm k)

theorem pairPerturbation_bounds {m : ℕ} {p : Fin m → ℝ}
    (hp : OpenParameterCube p) (z : PairIndex m) :
    -(1 : ℝ) / 4 < pairPerturbation p z ∧
      pairPerturbation p z < (1 : ℝ) / 4 := by
  rcases z with ⟨i, b⟩
  rcases hp i with ⟨hlow, hupp⟩
  cases b <;> norm_num [pairPerturbation] <;> constructor <;> linarith

theorem pairedSchedule_strict {m : ℕ} {p : Fin m → ℝ}
    (hp : OpenParameterCube p) : StrictSchedule (pairedSchedule p) := by
  intro i j hij
  have hnat : i.val + 1 ≤ j.val := Nat.succ_le_iff.mpr hij
  have hreal : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hnat
  have hi := (pairPerturbation_bounds hp ((pairEquiv m).symm i)).2
  have hj := (pairPerturbation_bounds hp ((pairEquiv m).symm j)).1
  dsimp [pairedSchedule]
  linarith

theorem pairedSchedule_positive {m : ℕ} {p : Fin m → ℝ}
    (hp : OpenParameterCube p) : ∀ i, 0 < pairedSchedule p i := by
  intro i
  have hi := (pairPerturbation_bounds hp ((pairEquiv m).symm i)).1
  have hnonneg : (0 : ℝ) ≤ i.val := by positivity
  dsimp [pairedSchedule]
  linarith

theorem pairedSchedule_crossing {m : ℕ} {p q : Fin m → ℝ}
    (hne : p ≠ q) : Crossing (pairedSchedule p) (pairedSchedule q) := by
  have hpoint : ∃ i, p i ≠ q i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨i, hi⟩ := hpoint
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · let kt := pairEquiv m (i, true)
    let kf := pairEquiv m (i, false)
    refine ⟨⟨kt, ?_⟩, ⟨kf, ?_⟩⟩
    · simp [pairedSchedule, pairPerturbation, kt, pairEquiv]
      linarith
    · simp [pairedSchedule, pairPerturbation, kf, pairEquiv]
      linarith
  · let kt := pairEquiv m (i, true)
    let kf := pairEquiv m (i, false)
    refine ⟨⟨kf, ?_⟩, ⟨kt, ?_⟩⟩
    · simp [pairedSchedule, pairPerturbation, kf, pairEquiv]
      linarith
    · simp [pairedSchedule, pairPerturbation, kt, pairEquiv]
      linarith

def pairedEndTime (m : ℕ) : ℝ :=
  2 * Fintype.card (PairIndex m) + 2

def pairedLatency (m : ℕ) : ℝ := pairedEndTime m + 1

theorem pairedLatency_nonnegative (m : ℕ) : 0 ≤ pairedLatency m := by
  dsimp [pairedLatency, pairedEndTime]
  positivity

theorem pairedSchedule_before_end {m : ℕ} {p : Fin m → ℝ}
    (hp : OpenParameterCube p) :
    ∀ i, pairedSchedule p i < pairedEndTime m := by
  intro i
  have hi := (pairPerturbation_bounds hp ((pairEquiv m).symm i)).2
  have hindex : (i.val : ℝ) < Fintype.card (PairIndex m) := by
    exact_mod_cast i.isLt
  dsimp [pairedSchedule, pairedEndTime]
  linarith

/-- Add one common arrival at the cut time.  This makes the prefix boundary a
visible transition while leaving all parameter-carrying arrivals strictly
before it. -/
def pairedScheduleWithEndpoint {m : ℕ} (p : Fin m → ℝ) :
    Fin (Fintype.card (PairIndex m) + 1) → ℝ :=
  fun k => if h : k.val < Fintype.card (PairIndex m) then
    pairedSchedule p ⟨k.val, h⟩
  else pairedEndTime m

theorem pairedScheduleWithEndpoint_strict {m : ℕ} {p : Fin m → ℝ}
    (hp : OpenParameterCube p) :
    StrictSchedule (pairedScheduleWithEndpoint p) := by
  intro i j hij
  by_cases hi : i.val < Fintype.card (PairIndex m)
  · by_cases hj : j.val < Fintype.card (PairIndex m)
    · unfold pairedScheduleWithEndpoint
      rw [dite_eq_left hi, dite_eq_left hj]
      exact pairedSchedule_strict hp hij
    · unfold pairedScheduleWithEndpoint
      rw [dite_eq_left hi, dite_eq_right hj]
      exact pairedSchedule_before_end hp ⟨i.val, hi⟩
  · have hilast : i.val = Fintype.card (PairIndex m) := by omega
    have hjbound : j.val ≤ Fintype.card (PairIndex m) := Nat.le_of_lt_succ j.isLt
    omega

theorem pairedScheduleWithEndpoint_positive {m : ℕ} {p : Fin m → ℝ}
    (hp : OpenParameterCube p) :
    ∀ i, 0 < pairedScheduleWithEndpoint p i := by
  intro i
  by_cases hi : i.val < Fintype.card (PairIndex m)
  · rw [pairedScheduleWithEndpoint, dite_eq_left hi]
    exact pairedSchedule_positive hp ⟨i.val, hi⟩
  · rw [pairedScheduleWithEndpoint, dite_eq_right hi]
    dsimp [pairedEndTime]
    positivity

theorem pairedScheduleWithEndpoint_le_end {m : ℕ} {p : Fin m → ℝ}
    (hp : OpenParameterCube p) :
    ∀ i, pairedScheduleWithEndpoint p i ≤ pairedEndTime m := by
  intro i
  by_cases hi : i.val < Fintype.card (PairIndex m)
  · rw [pairedScheduleWithEndpoint, dite_eq_left hi]
    exact (pairedSchedule_before_end hp ⟨i.val, hi⟩).le
  · rw [pairedScheduleWithEndpoint, dite_eq_right hi]

@[simp]
theorem pairedScheduleWithEndpoint_castSucc {m : ℕ} (p : Fin m → ℝ)
    (i : Fin (Fintype.card (PairIndex m))) :
    pairedScheduleWithEndpoint p (Fin.castSucc i) = pairedSchedule p i := by
  unfold pairedScheduleWithEndpoint
  have hi : (Fin.castSucc i).val < Fintype.card (PairIndex m) := i.isLt
  rw [dite_eq_left hi]
  apply congrArg (pairedSchedule p)
  exact Fin.ext rfl

def pairedPrefix {m : ℕ} (p : Fin m → ℝ) (hp : OpenParameterCube p) :
    WindowPrefix (Fintype.card (PairIndex m) + 1)
      (pairedEndTime m) (pairedLatency m) where
  times := pairedScheduleWithEndpoint p
  strict := pairedScheduleWithEndpoint_strict hp
  nonnegative := fun i => (pairedScheduleWithEndpoint_positive hp i).le
  beforeEnd := pairedScheduleWithEndpoint_le_end hp
  inWindow := by
    intro i
    have hpos := pairedScheduleWithEndpoint_positive hp i
    simp [pairedLatency]
    linarith

theorem pairedPrefix_crossing {m : ℕ} {p q : Fin m → ℝ}
    (hp : OpenParameterCube p) (hq : OpenParameterCube q) (hne : p ≠ q) :
    Crossing (pairedPrefix p hp).times (pairedPrefix q hq).times := by
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := pairedSchedule_crossing hne
  refine ⟨⟨Fin.castSucc i, ?_⟩, ⟨Fin.castSucc j, ?_⟩⟩
  · simpa [pairedPrefix] using hi
  · simpa [pairedPrefix] using hj

end

end LHA.Core
