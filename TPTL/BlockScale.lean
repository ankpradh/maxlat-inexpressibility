module

public import TPTL.OpenUnit
public import TPTL.DenseBlock
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Real coordinates for a densely completed finite event block
-/

@[expose] public section

namespace Temporal.DenseBlock

open Temporal
noncomputable section

namespace Point

def coord : Point len → ℝ
  | .event i => (i.val + 1 : ℕ) / (len + 1 : ℕ)
  | .gap k x => ((k.val : ℝ) + unitCoord x) / (len + 1 : ℕ)

private theorem denom_pos (len : ℕ) : (0 : ℝ) < (len + 1 : ℕ) := by
  exact_mod_cast Nat.succ_pos len

theorem coord_pos (p : Point len) : 0 < coord p := by
  cases p with
  | event i =>
      simp only [coord]
      positivity
  | gap k x =>
      simp only [coord]
      apply div_pos
      · have hk : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
        linarith [unitCoord_pos x]
      · exact denom_pos len

theorem coord_lt_one (p : Point len) : coord p < 1 := by
  cases p with
  | event i =>
      simp only [coord]
      rw [div_lt_one (denom_pos len)]
      exact_mod_cast Nat.succ_lt_succ i.isLt
  | gap k x =>
      simp only [coord]
      rw [div_lt_one (denom_pos len)]
      have hk : k.val < len + 1 := k.isLt
      have hkcast : (k.val : ℝ) + 1 ≤ (len + 1 : ℕ) := by
        exact_mod_cast hk
      linarith [unitCoord_lt_one x]

theorem before_iff_coord_lt (p q : Point len) :
    before p q ↔ coord p < coord q := by
  have hd := denom_pos len
  cases p with
  | event i =>
      cases q with
      | event j =>
          simp only [before, coord]
          rw [div_lt_div_iff_of_pos_right hd]
          push_cast
          constructor
          · intro h
            have hij : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast h
            linarith
          · intro h
            have hij : (i.val : ℝ) < (j.val : ℝ) := by linarith
            exact_mod_cast hij
      | gap k y =>
          simp only [before, coord]
          rw [div_lt_div_iff_of_pos_right hd]
          constructor
          · intro hik
            have hcast : ((i.val + 1 : ℕ) : ℝ) ≤ (k.val : ℝ) := by
              exact_mod_cast hik
            linarith [unitCoord_pos y]
          · intro h
            push_cast at h
            by_contra hnot
            have hki : k.val ≤ i.val := Nat.le_of_not_gt hnot
            have hcast : (k.val : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hki
            nlinarith [unitCoord_lt_one y]
  | gap k x =>
      cases q with
      | event i =>
          simp only [before, coord]
          rw [div_lt_div_iff_of_pos_right hd]
          constructor
          · intro hki
            have hcast : (k.val : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hki
            push_cast
            linarith [unitCoord_lt_one x]
          · intro h
            by_contra hnot
            have hik : i.val < k.val := Nat.lt_of_not_ge hnot
            have hcast : ((i.val + 1 : ℕ) : ℝ) ≤ (k.val : ℝ) := by
              exact_mod_cast hik
            linarith [unitCoord_pos x]
      | gap l y =>
          simp only [before, coord]
          rw [div_lt_div_iff_of_pos_right hd]
          constructor
          · rintro (hkl | ⟨rfl, hxy⟩)
            · have hcast : (k.val : ℝ) + 1 ≤ (l.val : ℝ) := by
                exact_mod_cast hkl
              linarith [unitCoord_lt_one x, unitCoord_pos y]
            · simpa [add_comm] using
                add_lt_add_left (unitCoord_strictMono hxy) (k.val : ℝ)
          · intro h
            rcases lt_trichotomy k.val l.val with hkl | hkl | hlk
            · exact Or.inl hkl
            · right
              have hfin : k = l := Fin.ext hkl
              subst l
              refine ⟨rfl, ?_⟩
              exact unitCoord_strictMono.lt_iff_lt.mp (by simpa using h)
            · have hcast : (l.val : ℝ) + 1 ≤ (k.val : ℝ) := by
                exact_mod_cast hlk
              exfalso
              nlinarith [unitCoord_pos x, unitCoord_lt_one y]

theorem coord_injective : Function.Injective (@coord len) := by
  intro p q h
  by_contra hpq
  rcases before_total_of_ne hpq with hpq | hqp
  · exact (ne_of_lt ((before_iff_coord_lt p q).mp hpq)) h
  · exact (ne_of_gt ((before_iff_coord_lt q p).mp hqp)) h

theorem coord_surjective_Ioo :
    Function.Surjective (fun p : Point len =>
      (⟨coord p, coord_pos p, coord_lt_one p⟩ : Set.Ioo (0 : ℝ) 1)) := by
  intro y
  let a : ℝ := (len + 1 : ℕ) * (y : ℝ)
  let k : ℕ := ⌊a⌋₊
  have ha0 : 0 < a := by
    dsimp [a]
    exact mul_pos (denom_pos len) y.2.1
  have hak : (k : ℝ) ≤ a := Nat.floor_le ha0.le
  have hak1 : a < (k : ℝ) + 1 := Nat.lt_floor_add_one a
  have halen : a < (len + 1 : ℕ) := by
    dsimp [a]
    nlinarith [y.2.2, denom_pos len]
  have hklen : k < len + 1 := (Nat.floor_lt ha0.le).2 halen
  by_cases heq : a = (k : ℝ)
  · have hk0 : 0 < k := by
      by_contra h
      have : k = 0 := Nat.eq_zero_of_not_pos h
      have hkcast : (k : ℝ) = 0 := by simp [this]
      linarith
    let i : Fin len := ⟨k - 1, by omega⟩
    refine ⟨.event i, Subtype.ext ?_⟩
    simp only [coord]
    dsimp [i]
    have hkcast : (((k - 1 + 1 : ℕ) : ℝ)) = (k : ℝ) := by
      rw [Nat.sub_add_cancel hk0]
    rw [hkcast, ← heq]
    dsimp [a]
    field_simp
  · have hka : (k : ℝ) < a := lt_of_le_of_ne hak (Ne.symm heq)
    have hfrac0 : 0 < a - k := sub_pos.mpr hka
    have hfrac1 : a - k < 1 := by linarith
    let gapIndex : Fin (len + 1) := ⟨k, hklen⟩
    let x := unitInv (a - k)
    refine ⟨.gap gapIndex x, Subtype.ext ?_⟩
    simp only [coord]
    change ((k : ℝ) + unitCoord x) / (len + 1 : ℕ) = (y : ℝ)
    rw [unitCoord_unitInv hfrac0 hfrac1]
    dsimp [a]
    field_simp
    ring

instance : Nonempty (Point len) :=
  ⟨.gap ⟨0, Nat.succ_pos len⟩ 0⟩

def equivOpenUnit : Point len ≃ Set.Ioo (0 : ℝ) 1 where
  toFun p := ⟨coord p, coord_pos p, coord_lt_one p⟩
  invFun := Function.invFun fun p : Point len =>
    (⟨coord p, coord_pos p, coord_lt_one p⟩ : Set.Ioo (0 : ℝ) 1)
  left_inv := Function.leftInverse_invFun (by
    intro p q h
    apply coord_injective
    exact congrArg Subtype.val h)
  right_inv := Function.rightInverse_invFun coord_surjective_Ioo

end Point
end
end Temporal.DenseBlock
