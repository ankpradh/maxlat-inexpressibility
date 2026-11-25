module

public import STL.DelaySets

/-!
# Finite Boolean combinations of real delay thresholds

`RealSet` contains the sets built from comparisons with nonnegative real
thresholds by complement and intersection. It includes every interval with
nonnegative endpoints as well as disconnected sets. `UsesIntervals` requires
every delay set of a formula to be such a set.
-/

@[expose] public section

namespace STL.RealIntervals

noncomputable section

inductive RealSet : Set ℝ → Prop
  | lt (a : ℝ) (ha : 0 ≤ a) : RealSet (Set.Iio a)
  | eq (a : ℝ) (ha : 0 ≤ a) : RealSet {a}
  | compl {I} : RealSet I → RealSet Iᶜ
  | inter {I J} : RealSet I → RealSet J → RealSet (I ∩ J)

theorem realSet_empty : RealSet (∅ : Set ℝ) := by
  simpa only [Set.inter_compl_self] using
    (RealSet.lt 0 le_rfl).inter (RealSet.lt 0 le_rfl).compl

theorem realSet_univ : RealSet (Set.univ : Set ℝ) := by
  simpa only [Set.compl_empty] using realSet_empty.compl

theorem realSet_Ici (a : ℝ) (ha : 0 ≤ a) : RealSet (Set.Ici a) := by
  simpa only [Set.compl_Iio] using (RealSet.lt a ha).compl

theorem realSet_Iic (a : ℝ) (ha : 0 ≤ a) : RealSet (Set.Iic a) := by
  have h := ((RealSet.lt a ha).compl.inter (RealSet.eq a ha).compl).compl
  convert h using 1
  ext x
  simp only [Set.mem_Iic, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_Iio, Set.mem_singleton_iff]
  simpa only [not_and_or, not_not] using (le_iff_lt_or_eq : x ≤ a ↔ _)

theorem realSet_Icc (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : RealSet (Set.Icc a b) :=
  (realSet_Ici a ha).inter (realSet_Iic b hb)

theorem realSet_Ioi (a : ℝ) (ha : 0 ≤ a) : RealSet (Set.Ioi a) := by
  simpa only [Set.compl_Iic] using (realSet_Iic a ha).compl

theorem realSet_Ico (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : RealSet (Set.Ico a b) :=
  (realSet_Ici a ha).inter (.lt b hb)

theorem realSet_Ioc (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : RealSet (Set.Ioc a b) :=
  (realSet_Ioi a ha).inter (realSet_Iic b hb)

theorem realSet_Ioo (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : RealSet (Set.Ioo a b) :=
  (realSet_Ioi a ha).inter (.lt b hb)

/-- Every delay constraint is a finite Boolean combination of real thresholds. -/
def UsesIntervals (φ : STL.Formula) : Prop :=
  ∀ I ∈ STL.Formula.delays φ, RealSet I

@[simp] theorem usesIntervals_atom (p : Predicate) : UsesIntervals (.atom p) := by
  simp [UsesIntervals, Formula.delays]

@[simp] theorem usesIntervals_top : UsesIntervals .top := by
  simp [UsesIntervals, Formula.delays]

@[simp] theorem usesIntervals_neg (φ : Formula) :
    UsesIntervals (.neg φ) ↔ UsesIntervals φ := Iff.rfl

@[simp] theorem usesIntervals_and (φ ψ : Formula) :
    UsesIntervals (.and φ ψ) ↔ UsesIntervals φ ∧ UsesIntervals ψ := by
  simp [UsesIntervals, Formula.delays, or_imp, forall_and]

@[simp] theorem usesIntervals_until (I : Set ℝ) (φ ψ : Formula) :
    UsesIntervals (.until I φ ψ) ↔ RealSet I ∧ UsesIntervals φ ∧ UsesIntervals ψ := by
  simp [UsesIntervals, Formula.delays, or_imp, forall_and]

end

end STL.RealIntervals
