module

public import TPTL.Semantics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# An explicit order isomorphism from the real line to the open unit interval
-/

@[expose] public section

namespace Temporal

noncomputable section

def unitCoord (x : ℝ) : ℝ :=
  if x < 0 then 1 / (2 - x) else 1 - 1 / (2 + x)

theorem unitCoord_pos (x : ℝ) : 0 < unitCoord x := by
  unfold unitCoord
  split_ifs with hx
  · exact one_div_pos.mpr (by linarith)
  · have hx0 : 0 ≤ x := le_of_not_gt hx
    have hden : 1 < 2 + x := by linarith
    have hrec : 1 / (2 + x) < 1 := by
      rw [div_lt_one (by linarith)]
      exact hden
    linarith

theorem unitCoord_lt_one (x : ℝ) : unitCoord x < 1 := by
  unfold unitCoord
  split_ifs with hx
  · have hden : 1 < 2 - x := by linarith
    rw [div_lt_one (by linarith)]
    exact hden
  · have hx0 : 0 ≤ x := le_of_not_gt hx
    have hrec : 0 < 1 / (2 + x) := by positivity
    linarith

theorem unitCoord_lt_half_of_neg {x : ℝ} (hx : x < 0) :
    unitCoord x < 1 / 2 := by
  rw [unitCoord, ite_eq_left hx]
  rw [div_lt_div_iff₀ (by linarith : (0 : ℝ) < 2 - x)
    (by norm_num : (0 : ℝ) < 2)]
  nlinarith

theorem half_le_unitCoord_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 / 2 ≤ unitCoord x := by
  rw [unitCoord, ite_eq_right (not_lt.mpr hx)]
  have hden : (0 : ℝ) < 2 + x := by linarith
  have hrec : 1 / (2 + x) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  linarith

theorem unitCoord_strictMono : StrictMono unitCoord := by
  intro x y hxy
  by_cases hx : x < 0
  · by_cases hy : y < 0
    · rw [unitCoord, ite_eq_left hx, unitCoord, ite_eq_left hy]
      have hdx : (0 : ℝ) < 2 - x := by linarith
      have hdy : (0 : ℝ) < 2 - y := by linarith
      rw [div_lt_div_iff₀ hdx hdy]
      nlinarith
    · exact lt_of_lt_of_le (unitCoord_lt_half_of_neg hx)
        (half_le_unitCoord_of_nonneg (le_of_not_gt hy))
  · have hx0 : 0 ≤ x := le_of_not_gt hx
    have hy0 : 0 ≤ y := le_trans hx0 hxy.le
    rw [unitCoord, ite_eq_right hx, unitCoord, ite_eq_right (not_lt.mpr hy0)]
    have hdx : (0 : ℝ) < 2 + x := by linarith
    have hdy : (0 : ℝ) < 2 + y := by linarith
    have hrec : 1 / (2 + y) < 1 / (2 + x) := by
      rw [div_lt_div_iff₀ hdy hdx]
      nlinarith
    linarith

def unitInv (y : ℝ) : ℝ :=
  if y < 1 / 2 then 2 - 1 / y else 1 / (1 - y) - 2

theorem unitInv_unitCoord (x : ℝ) : unitInv (unitCoord x) = x := by
  by_cases hx : x < 0
  · rw [unitInv, ite_eq_left (unitCoord_lt_half_of_neg hx), unitCoord, ite_eq_left hx]
    have hne : 2 - x ≠ 0 := by linarith
    field_simp
    ring
  · have hx0 : 0 ≤ x := le_of_not_gt hx
    rw [unitInv, ite_eq_right (not_lt.mpr (half_le_unitCoord_of_nonneg hx0)),
      unitCoord, ite_eq_right hx]
    have hne : 2 + x ≠ 0 := by linarith
    field_simp
    ring

theorem unitCoord_unitInv {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    unitCoord (unitInv y) = y := by
  by_cases hy : y < 1 / 2
  · have hinv : unitInv y < 0 := by
      rw [unitInv, ite_eq_left hy]
      have hrec : 2 < 1 / y := by
        rw [lt_div_iff₀ hy0]
        nlinarith
      linarith
    rw [unitCoord, ite_eq_left hinv, unitInv, ite_eq_left hy]
    have hyne : y ≠ 0 := ne_of_gt hy0
    field_simp
    ring
  · have hyhalf : 1 / 2 ≤ y := le_of_not_gt hy
    have hinv : 0 ≤ unitInv y := by
      rw [unitInv, ite_eq_right hy]
      have hone : 0 < 1 - y := by linarith
      have hrec : 2 ≤ 1 / (1 - y) := by
        rw [le_div_iff₀ hone]
        nlinarith
      linarith
    rw [unitCoord, ite_eq_right (not_lt.mpr hinv), unitInv, ite_eq_right hy]
    have hne : 1 - y ≠ 0 := by linarith
    field_simp
    ring

def realOrderIsoOpenUnit : ℝ ≃o Set.Ioo (0 : ℝ) 1 where
  toFun x := ⟨unitCoord x, unitCoord_pos x, unitCoord_lt_one x⟩
  invFun y := unitInv y
  left_inv := unitInv_unitCoord
  right_inv y := Subtype.ext (unitCoord_unitInv y.2.1 y.2.2)
  map_rel_iff' := unitCoord_strictMono.le_iff_le

end
end Temporal
