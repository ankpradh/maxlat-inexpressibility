module

public import STL.Intervals.Rational.Phase
public import STL.Intervals.Rational.Intervals
public import TPTL.RationalGrid

/-! Decompose every real time into a grid cell and an ordered phase. Metric
comparisons to grid constants use only the cell numbers and phase order. -/

@[expose] public section

namespace STL.RationalIntervals

noncomputable section

open Temporal

def stamp (T : ℝ) (n : ℕ) (p : Phase) : ℝ := ((n : ℝ) + coord p) * T

theorem stamp_bounds {T : ℝ} (hT : 0 < T) (n : ℕ) (p : Phase) :
    (n : ℝ) * T ≤ stamp T n p ∧ stamp T n p < ((n : ℝ) + 1) * T := by
  constructor <;> dsimp [stamp] <;>
    nlinarith [coord_nonneg p, coord_lt_one p]

theorem stamp_nonneg {T : ℝ} (hT : 0 < T) (n : ℕ) (p : Phase) :
    0 ≤ stamp T n p :=
  (mul_nonneg (Nat.cast_nonneg n) hT.le).trans (stamp_bounds hT n p).1

def timed (T : ℝ) (hT : 0 < T) (n : ℕ) (p : Phase) : Time :=
  ⟨stamp T n p, stamp_nonneg hT n p⟩

theorem stamp_surjective {T : ℝ} (hT : 0 < T) (t : Time) :
    ∃ n p, timed T hT n p = t := by
  let z : ℝ := (t : ℝ) / T
  let n : ℕ := ⌊z⌋₊
  have hn : (n : ℝ) ≤ z := Nat.floor_le (div_nonneg t.2 hT.le)
  have hn1 : z < (n : ℝ) + 1 := Nat.lt_floor_add_one z
  let x : UnitInterval := ⟨z - n, by constructor <;> linarith⟩
  obtain ⟨p, hp⟩ := coord_surjective x
  refine ⟨n, p, Subtype.ext ?_⟩
  change ((n : ℝ) + coord p) * T = (t : ℝ)
  rw [hp]
  dsimp [x, z]
  field_simp
  all_goals ring

theorem stamp_order {T : ℝ} (hT : 0 < T) {n m : ℕ} {p u s v : Phase}
    (h : coord p < coord u ↔ coord s < coord v) :
    stamp T n p < stamp T m u ↔ stamp T n s < stamp T m v := by
  simp only [stamp, mul_lt_mul_iff_left₀ hT]
  rcases lt_trichotomy n m with hnm | rfl | hmn
  · have hc : (n : ℝ) + 1 ≤ m := by exact_mod_cast (show n + 1 ≤ m by omega)
    constructor <;> intro _ <;> linarith [coord_lt_one p, coord_lt_one s,
      coord_nonneg u, coord_nonneg v]
  · simpa only [add_lt_add_iff_left] using h
  · have hc : (m : ℝ) + 1 ≤ n := by exact_mod_cast (show m + 1 ≤ n by omega)
    constructor <;> intro h <;> linarith [coord_lt_one u, coord_lt_one v,
      coord_nonneg p, coord_nonneg s]

theorem stamp_metric {T : ℝ} (hT : 0 < T) {n m k : ℕ} {p u s v : Phase}
    (hf : coord p < coord u ↔ coord s < coord v)
    (hb : coord u < coord p ↔ coord v < coord s) :
    (stamp T m u - stamp T n p < (k : ℝ) * T ↔
      stamp T m v - stamp T n s < (k : ℝ) * T) ∧
    (stamp T m u - stamp T n p = (k : ℝ) * T ↔
      stamp T m v - stamp T n s = (k : ℝ) * T) := by
  by_cases hnm : n ≤ m
  · have hp0 : 0 ≤ coord p * T := mul_nonneg (coord_nonneg p) hT.le
    have hu0 : 0 ≤ coord u * T := mul_nonneg (coord_nonneg u) hT.le
    have hs0 : 0 ≤ coord s * T := mul_nonneg (coord_nonneg s) hT.le
    have hv0 : 0 ≤ coord v * T := mul_nonneg (coord_nonneg v) hT.le
    have hpT : coord p * T < T := by nlinarith [coord_lt_one p]
    have huT : coord u * T < T := by nlinarith [coord_lt_one u]
    have hsT : coord s * T < T := by nlinarith [coord_lt_one s]
    have hvT : coord v * T < T := by nlinarith [coord_lt_one v]
    have hback : coord u * T < coord p * T ↔ coord v * T < coord s * T := by
      simpa only [mul_lt_mul_iff_left₀ hT] using hb
    have he : coord p = coord u ↔ coord s = coord v := by
      constructor <;> intro he
      · apply le_antisymm
        · exact le_of_not_gt (fun h => (ne_of_lt (hb.mpr h)) he.symm)
        · exact le_of_not_gt (fun h => (ne_of_lt (hf.mpr h)) he)
      · apply le_antisymm
        · exact le_of_not_gt (fun h => (ne_of_lt (hb.mp h)) he.symm)
        · exact le_of_not_gt (fun h => (ne_of_lt (hf.mp h)) he)
    have heT : coord p * T = coord u * T ↔ coord s * T = coord v * T := by
      simpa only [mul_left_inj' (ne_of_gt hT)] using he
    have hlt := RationalGrid.grid_delay_lt_iff hT hp0 hpT hu0 huT hs0 hsT hv0 hvT hnm hback (k := k)
    have heq := RationalGrid.grid_delay_eq_iff hT hp0 hpT hu0 huT hs0 hsT hv0 hvT hnm heT (k := k)
    constructor
    · simpa only [stamp, add_mul] using hlt
    · simpa only [stamp, add_mul] using heq
  · have hmn : m < n := Nat.lt_of_not_ge hnm
    have hc : (m : ℝ) + 1 ≤ n := by exact_mod_cast (show m + 1 ≤ n by omega)
    have hl : stamp T m u < stamp T n p := by
      dsimp [stamp]
      apply mul_lt_mul_of_pos_right _ hT
      linarith [coord_nonneg p, coord_lt_one u]
    have hr : stamp T m v < stamp T n s := by
      dsimp [stamp]
      apply mul_lt_mul_of_pos_right _ hT
      linarith [coord_nonneg s, coord_lt_one v]
    have hk : 0 ≤ (k : ℝ) * T := mul_nonneg (Nat.cast_nonneg _) hT.le
    constructor
    · constructor <;> intro _ <;> linarith
    · constructor <;> intro h <;> linarith

theorem exists_small_grid (qs : List ℚ) (hq : ∀ q ∈ qs, 0 ≤ q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ T < ε ∧ ∀ q ∈ qs, ∃ k : ℕ, (q : ℝ) = k * T := by
  obtain ⟨D, hD, hqs⟩ := RationalGrid.list_common_denominator qs hq
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
  let T : ℝ := 1 / ((D : ℝ) * (M + 1))
  have hDR : 0 < (D : ℝ) := by exact_mod_cast hD
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  refine ⟨T, by dsimp [T]; positivity, ?_, ?_⟩
  · apply lt_of_le_of_lt _ hM
    dsimp [T]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  · intro q hq
    obtain ⟨n, hn⟩ := hqs q hq
    refine ⟨n * (M + 1), ?_⟩
    rw [hn]
    dsimp [T]
    push_cast
    field_simp

end

end STL.RationalIntervals
