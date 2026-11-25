module

public import TPTL.Semantics
public import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

/-! # A common positive grid for finitely many rational constants -/

@[expose] public section

namespace Temporal.RationalGrid

noncomputable section

theorem nonnegative_rat_num {q : ℚ} (hq : 0 ≤ q) : 0 ≤ q.num := by
  by_contra h
  have hnum : (q.num : ℚ) < 0 := by exact_mod_cast (Int.lt_of_not_ge h)
  have hden : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have hqneg : q < 0 := by
    rw [← Rat.num_div_den q]
    exact div_neg_of_neg_of_pos hnum hden
  exact (not_lt_of_ge hq) hqneg

theorem nonnegative_rat_as_nat_div {q : ℚ} (hq : 0 ≤ q) :
    ∃ n d : ℕ, 0 < d ∧ (q : ℝ) = (n : ℝ) / d := by
  let n := q.num.toNat
  let d := q.den
  have hnum := nonnegative_rat_num hq
  have hn : (n : ℤ) = q.num := Int.toNat_of_nonneg hnum
  refine ⟨n, d, q.den_pos, ?_⟩
  have hnR : (q.num : ℝ) = (n : ℝ) := by exact_mod_cast hn.symm
  rw [Rat.cast_def]
  rw [hnR]

theorem list_common_denominator :
    ∀ (L : List ℚ), (∀ q ∈ L, 0 ≤ q) →
      ∃ D : ℕ, 0 < D ∧ ∀ q ∈ L,
        ∃ n : ℕ, (q : ℝ) = (n : ℝ) / D := by
  intro L
  induction L with
  | nil =>
      intro _
      exact ⟨1, by decide, by simp⟩
  | cons q L ih =>
      intro hnonneg
      obtain ⟨n, d, hd, hq⟩ := nonnegative_rat_as_nat_div (hnonneg q (by simp))
      obtain ⟨D, hD, htail⟩ := ih (by
        intro x hx
        exact hnonneg x (by simp [hx]))
      refine ⟨d * D, Nat.mul_pos hd hD, ?_⟩
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · refine ⟨n * D, ?_⟩
        rw [hq]
        push_cast
        field_simp
      · obtain ⟨m, hm⟩ := htail x hx
        refine ⟨m * d, ?_⟩
        rw [hm]
        push_cast
        field_simp


theorem period_cast_split {n m : Nat} (hnm : n ≤ m) :
    (m : ℝ) = (n : ℝ) + (m - n : Nat) := by
  rw [← Nat.cast_add]
  congr
  omega

theorem grid_delay_lt_iff {T x y x' y' : ℝ} {n m k : Nat}
    (hT : 0 < T) (hx₀ : 0 ≤ x) (hxT : x < T)
    (hy₀ : 0 ≤ y) (hyT : y < T)
    (hx₀' : 0 ≤ x') (hxT' : x' < T)
    (hy₀' : 0 ≤ y') (hyT' : y' < T)
    (hnm : n ≤ m) (hlt : (y < x ↔ y' < x')) :
    ((m : ℝ) * T + y - ((n : ℝ) * T + x) < (k : ℝ) * T ↔
      (m : ℝ) * T + y' - ((n : ℝ) * T + x') < (k : ℝ) * T) := by
  have hm := period_cast_split (n := n) (m := m) hnm
  by_cases hdk : m - n < k
  · have hcast : ((m - n : Nat) : ℝ) + 1 ≤ (k : ℝ) := by
      exact_mod_cast (show m - n + 1 ≤ k by omega)
    constructor <;> intro _ <;> nlinarith
  · by_cases hkd : k < m - n
    · have hcast : ((k : Nat) : ℝ) + 1 ≤ (m - n : Nat) := by
        exact_mod_cast (show k + 1 ≤ m - n by omega)
      constructor <;> intro h <;> nlinarith
    · have heq : m - n = k := by omega
      rw [heq] at hm
      constructor <;> intro h
      · have hyx : y < x := by nlinarith
        have hyx' := hlt.mp hyx
        nlinarith
      · have hyx' : y' < x' := by nlinarith
        have hyx := hlt.mpr hyx'
        nlinarith

theorem grid_delay_eq_iff {T x y x' y' : ℝ} {n m k : Nat}
    (hT : 0 < T) (hx₀ : 0 ≤ x) (hxT : x < T)
    (hy₀ : 0 ≤ y) (hyT : y < T)
    (hx₀' : 0 ≤ x') (hxT' : x' < T)
    (hy₀' : 0 ≤ y') (hyT' : y' < T)
    (hnm : n ≤ m) (heqPhase : (x = y ↔ x' = y')) :
    ((m : ℝ) * T + y - ((n : ℝ) * T + x) = (k : ℝ) * T ↔
      (m : ℝ) * T + y' - ((n : ℝ) * T + x') = (k : ℝ) * T) := by
  have hm := period_cast_split (n := n) (m := m) hnm
  by_cases hdk : m - n < k
  · have hcast : ((m - n : Nat) : ℝ) + 1 ≤ (k : ℝ) := by
      exact_mod_cast (show m - n + 1 ≤ k by omega)
    constructor <;> intro h <;> nlinarith
  · by_cases hkd : k < m - n
    · have hcast : ((k : Nat) : ℝ) + 1 ≤ (m - n : Nat) := by
        exact_mod_cast (show k + 1 ≤ m - n by omega)
      constructor <;> intro h <;> nlinarith
    · have heq : m - n = k := by omega
      rw [heq] at hm
      constructor <;> intro h
      · have hxy : x = y := by nlinarith
        have hxy' := heqPhase.mp hxy
        nlinarith
      · have hxy' : x' = y' := by nlinarith
        have hxy := heqPhase.mpr hxy'
        nlinarith

end
end Temporal.RationalGrid
