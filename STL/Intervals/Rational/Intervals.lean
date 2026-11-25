module

public import STL.DelaySets

/-!
# Rational delay constraints

Finite Boolean combinations of nonnegative rational threshold tests include
bounded, unbounded, open, closed, and punctual intervals. `UsesIntervals`
requires every delay set of a formula to be such a combination.
-/

@[expose] public section

namespace STL.RationalIntervals

inductive RationalSet : Set ℝ → Prop
  | lt (q : ℚ) (hq : 0 ≤ q) : RationalSet (Set.Iio (q : ℝ))
  | eq (q : ℚ) (hq : 0 ≤ q) : RationalSet {(q : ℝ)}
  | compl {I} : RationalSet I → RationalSet Iᶜ
  | inter {I J} : RationalSet I → RationalSet J → RationalSet (I ∩ J)

theorem rationalSet_Ici (q : ℚ) (hq : 0 ≤ q) : RationalSet (Set.Ici (q : ℝ)) := by
  simpa only [Set.compl_Iio] using (RationalSet.lt q hq).compl

theorem rationalSet_Iic (q : ℚ) (hq : 0 ≤ q) : RationalSet (Set.Iic (q : ℝ)) := by
  have h := ((RationalSet.lt q hq).compl.inter (RationalSet.eq q hq).compl).compl
  convert h using 1
  ext x
  simp only [Set.mem_Iic, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_Iio,
    Set.mem_singleton_iff]
  simpa only [not_and_or, not_not] using (le_iff_lt_or_eq : x ≤ (q : ℝ) ↔ _)

theorem rationalSet_Icc (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    RationalSet (Set.Icc (a : ℝ) (b : ℝ)) := by
  exact (rationalSet_Ici a ha).inter (rationalSet_Iic b hb)

theorem rationalSet_Ioi (q : ℚ) (hq : 0 ≤ q) : RationalSet (Set.Ioi (q : ℝ)) := by
  simpa only [Set.compl_Iic] using (rationalSet_Iic q hq).compl

theorem rationalSet_Ico (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    RationalSet (Set.Ico (a : ℝ) (b : ℝ)) :=
  (rationalSet_Ici a ha).inter (.lt b hb)

theorem rationalSet_Ioc (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    RationalSet (Set.Ioc (a : ℝ) (b : ℝ)) :=
  (rationalSet_Ioi a ha).inter (rationalSet_Iic b hb)

theorem rationalSet_Ioo (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    RationalSet (Set.Ioo (a : ℝ) (b : ℝ)) :=
  (rationalSet_Ioi a ha).inter (.lt b hb)

/-- Every delay constraint is a finite Boolean combination of rational thresholds. -/
def UsesIntervals (φ : Formula) : Prop :=
  ∀ I ∈ STL.Formula.delays φ, RationalSet I

def SameThresholds (qs : List ℚ) (x y : ℝ) : Prop :=
  ∀ q ∈ qs, (x < (q : ℝ) ↔ y < (q : ℝ)) ∧ (x = (q : ℝ) ↔ y = (q : ℝ))

theorem RationalSet.finite_thresholds {I : Set ℝ} (h : RationalSet I) :
    ∃ qs : List ℚ, (∀ q ∈ qs, 0 ≤ q) ∧
      ∀ x y, SameThresholds qs x y → (x ∈ I ↔ y ∈ I) := by
  induction h with
  | lt q hq => exact ⟨[q], by simpa, fun x y h => (h q (by simp)).1⟩
  | eq q hq => exact ⟨[q], by simpa, fun x y h => (h q (by simp)).2⟩
  | compl h ih =>
      obtain ⟨qs, hqs, he⟩ := ih
      exact ⟨qs, hqs, fun x y h => not_congr (he x y h)⟩
  | inter hI hJ ihI ihJ =>
      obtain ⟨qs, hqs, he⟩ := ihI
      obtain ⟨rs, hrs, hf⟩ := ihJ
      refine ⟨qs ++ rs, ?_, ?_⟩
      · intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact hqs q hq
        · exact hrs q hq
      · intro x y h
        exact and_congr (he x y (fun q hq => h q (by simp [hq])))
          (hf x y (fun q hq => h q (by simp [hq])))

theorem finite_delay_thresholds (Is : List (Set ℝ)) (h : ∀ I ∈ Is, RationalSet I) :
    ∃ qs : List ℚ, (∀ q ∈ qs, 0 ≤ q) ∧
      ∀ x y, SameThresholds qs x y → ∀ I ∈ Is, (x ∈ I ↔ y ∈ I) := by
  induction Is with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons I Is ih =>
      obtain ⟨qs, hqs, he⟩ := (h I (by simp)).finite_thresholds
      obtain ⟨rs, hrs, hf⟩ := ih (fun J hJ => h J (by simp [hJ]))
      refine ⟨qs ++ rs, ?_, ?_⟩
      · intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact hqs q hq
        · exact hrs q hq
      · intro x y hxy J hJ
        rcases List.mem_cons.mp hJ with rfl | hJ
        · exact he x y (fun q hq => hxy q (by simp [hq]))
        · exact hf x y (fun q hq => hxy q (by simp [hq])) J hJ

end STL.RationalIntervals
