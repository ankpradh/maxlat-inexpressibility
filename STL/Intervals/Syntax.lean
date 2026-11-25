module

public import STL.Intervals.Basic

/-!
# STL with explicit real intervals

An interval has a real lower endpoint, an optional real upper endpoint, and
an independent choice of open or closed boundary at each end. A missing upper
endpoint makes the interval unbounded. `Formula.untilInterval` is the until
whose delay set is the interval, so its satisfaction is given by `sat`.
`StandardIntervals.UsesIntervals` admits only such intervals, which form a
subclass of the finite Boolean combinations in `RealIntervals`.
-/

@[expose] public section

namespace STL

noncomputable section

structure Interval where
  lower : ℝ
  upper : Option ℝ
  lowerClosed : Bool
  upperClosed : Bool

namespace Interval

/-- All finite endpoints are nonnegative. -/
def Nonnegative (I : Interval) : Prop :=
  0 ≤ I.lower ∧ ∀ u, I.upper = some u → 0 ≤ u

def toSet (I : Interval) : Set ℝ :=
  (if I.lowerClosed then Set.Ici I.lower else Set.Ioi I.lower) ∩
    match I.upper with
    | none => Set.univ
    | some u => if I.upperClosed then Set.Iic u else Set.Iio u

@[simp] theorem mem_toSet (I : Interval) (d : ℝ) :
    d ∈ I.toSet ↔
      (if I.lowerClosed then I.lower ≤ d else I.lower < d) ∧
        match I.upper with
        | none => True
        | some u => if I.upperClosed then d ≤ u else d < u := by
  cases I with
  | mk lower upper lowerClosed upperClosed =>
      cases lowerClosed <;> cases upper <;> cases upperClosed <;> simp [toSet]

@[simp] theorem toSet_Icc (a b : ℝ) :
    (⟨a, some b, true, true⟩ : Interval).toSet = Set.Icc a b := rfl

@[simp] theorem toSet_Ico (a b : ℝ) :
    (⟨a, some b, true, false⟩ : Interval).toSet = Set.Ico a b := rfl

@[simp] theorem toSet_Ioc (a b : ℝ) :
    (⟨a, some b, false, true⟩ : Interval).toSet = Set.Ioc a b := rfl

@[simp] theorem toSet_Ioo (a b : ℝ) :
    (⟨a, some b, false, false⟩ : Interval).toSet = Set.Ioo a b := rfl

@[simp] theorem toSet_Ici (a : ℝ) (upperClosed : Bool) :
    (⟨a, none, true, upperClosed⟩ : Interval).toSet = Set.Ici a := by
  simp [toSet]

@[simp] theorem toSet_Ioi (a : ℝ) (upperClosed : Bool) :
    (⟨a, none, false, upperClosed⟩ : Interval).toSet = Set.Ioi a := by
  simp [toSet]

@[simp] theorem toSet_singleton (a : ℝ) :
    (⟨a, some a, true, true⟩ : Interval).toSet = {a} := by
  simp

theorem realSet_toSet {I : Interval} (hI : I.Nonnegative) :
    RealIntervals.RealSet I.toSet := by
  unfold toSet
  apply RealIntervals.RealSet.inter
  · cases I.lowerClosed
    · exact RealIntervals.realSet_Ioi I.lower hI.1
    · exact RealIntervals.realSet_Ici I.lower hI.1
  · cases hu : I.upper with
    | none => exact RealIntervals.realSet_univ
    | some u =>
        have hu0 := hI.2 u hu
        cases I.upperClosed
        · exact RealIntervals.RealSet.lt u hu0
        · exact RealIntervals.realSet_Iic u hu0

end Interval

/-- The until whose delay set is the interval `I`. -/
def Formula.untilInterval (I : Interval) (φ ψ : Formula) : Formula :=
  .until I.toSet φ ψ

namespace StandardIntervals

/-- Every until uses a single interval with nonnegative finite endpoints. -/
def UsesIntervals (φ : Formula) : Prop :=
  ∀ J ∈ φ.delays, ∃ I : Interval, I.Nonnegative ∧ I.toSet = J

theorem UsesIntervals.to_realIntervals {φ : Formula} (hφ : UsesIntervals φ) :
    RealIntervals.UsesIntervals φ := by
  intro J hJ
  obtain ⟨I, hI, rfl⟩ := hφ J hJ
  exact Interval.realSet_toSet hI

@[simp] theorem usesIntervals_atom (p : Predicate) : UsesIntervals (.atom p) := by
  simp [UsesIntervals, Formula.delays]

@[simp] theorem usesIntervals_top : UsesIntervals .top := by
  simp [UsesIntervals, Formula.delays]

@[simp] theorem usesIntervals_neg (φ : Formula) :
    UsesIntervals (.neg φ) ↔ UsesIntervals φ := Iff.rfl

@[simp] theorem usesIntervals_and (φ ψ : Formula) :
    UsesIntervals (.and φ ψ) ↔ UsesIntervals φ ∧ UsesIntervals ψ := by
  simp [UsesIntervals, Formula.delays, or_imp, forall_and]

@[simp] theorem usesIntervals_untilInterval (I : Interval) (φ ψ : Formula)
    (hI : I.Nonnegative) :
    UsesIntervals (Formula.untilInterval I φ ψ) ↔ UsesIntervals φ ∧ UsesIntervals ψ := by
  have h : ∃ J : Interval, J.Nonnegative ∧ J.toSet = I.toSet := ⟨I, hI, rfl⟩
  simp [UsesIntervals, Formula.untilInterval, Formula.delays, or_imp, forall_and, h]

end StandardIntervals

end

end STL
