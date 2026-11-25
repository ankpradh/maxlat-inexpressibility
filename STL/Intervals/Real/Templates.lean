module

public import STL.Intervals.Rational.Intervals
public import Common.LinearArithmetic.Syntax

/-! Finite parameter templates for `STL.Formula`. These are
used only to vary interval endpoints in the transfer argument. -/

@[expose] public section

namespace STL.RealIntervals

inductive Delay (α : Type)
  | lt (a : α)
  | eq (a : α)
  | compl (I : Delay α)
  | inter (I J : Delay α)

namespace Delay

def toSet (θ : α → ℝ) : Delay α → Set ℝ
  | .lt a => Set.Iio (θ a)
  | .eq a => {θ a}
  | .compl I => (I.toSet θ)ᶜ
  | .inter I J => I.toSet θ ∩ J.toSet θ

def params : Delay α → List α
  | .lt a | .eq a => [a]
  | .compl I => I.params
  | .inter I J => I.params ++ J.params

def map (f : α → β) : Delay α → Delay β
  | .lt a => .lt (f a)
  | .eq a => .eq (f a)
  | .compl I => .compl (I.map f)
  | .inter I J => .inter (I.map f) (J.map f)

theorem toSet_map_congr (I : Delay α) (f : α → β) (θ : β → ℝ) (η : α → ℝ)
    (h : ∀ a ∈ I.params, θ (f a) = η a) : (I.map f).toSet θ = I.toSet η := by
  induction I with
  | lt a => simp only [map, toSet]; rw [h a (by simp [params])]
  | eq a => simp only [map, toSet]; rw [h a (by simp [params])]
  | compl I ih => exact congrArg (fun S : Set ℝ => Sᶜ) (ih h)
  | inter I J ih ih' =>
      simp only [map, toSet]
      rw [ih (fun a ha => h a (by simp [params, ha])), ih' (fun a ha => h a (by simp [params, ha]))]

theorem rational (I : Delay α) (θ : α → ℚ) (hθ : ∀ a, 0 ≤ θ a) :
    STL.RationalIntervals.RationalSet (I.toSet (fun a => (θ a : ℝ))) := by
  induction I with
  | lt a => exact .lt (θ a) (hθ a)
  | eq a => exact .eq (θ a) (hθ a)
  | compl I ih => exact ih.compl
  | inter I J ih ih' => exact ih.inter ih'

def compile (θ : α → Common.LinearArithmetic.Term n) (d : Common.LinearArithmetic.Term n) :
    Delay α → Common.LinearArithmetic.Formula n
  | .lt a => .lt d (θ a)
  | .eq a => .eq d (θ a)
  | .compl I => .neg (I.compile θ d)
  | .inter I J => .and (I.compile θ d) (J.compile θ d)

theorem compile_correct (I : Delay α) (θ : α → Common.LinearArithmetic.Term n)
    (d : Common.LinearArithmetic.Term n) (v : Fin n → ℝ) :
    (I.compile θ d).Holds v ↔ d.eval v ∈ I.toSet (fun a => (θ a).eval v) := by
  induction I with
  | lt a => exact Common.LinearArithmetic.Formula.holds_lt _ _ _
  | eq a => exact Common.LinearArithmetic.Formula.holds_eq _ _ _
  | compl I ih => exact not_congr ih
  | inter I J ih ih' => exact and_congr ih ih'

end Delay

inductive Expr (α : Type)
  | atom (p : STL.Predicate)
  | top
  | neg (φ : Expr α)
  | and (φ ψ : Expr α)
  | until (I : Delay α) (φ ψ : Expr α)

namespace Expr

def toFormula (θ : α → ℝ) : Expr α → STL.Formula
  | .atom p => .atom p
  | .top => .top
  | .neg φ => .neg (φ.toFormula θ)
  | .and φ ψ => .and (φ.toFormula θ) (ψ.toFormula θ)
  | .until I φ ψ => .until (I.toSet θ) (φ.toFormula θ) (ψ.toFormula θ)

def atoms : Expr α → List STL.Predicate
  | .atom p => [p]
  | .top => []
  | .neg φ => φ.atoms
  | .and φ ψ | .until _ φ ψ => φ.atoms ++ ψ.atoms

def params : Expr α → List α
  | .atom _ | .top => []
  | .neg φ => φ.params
  | .and φ ψ => φ.params ++ ψ.params
  | .until I φ ψ => I.params ++ (φ.params ++ ψ.params)

def map (f : α → β) : Expr α → Expr β
  | .atom p => .atom p
  | .top => .top
  | .neg φ => .neg (φ.map f)
  | .and φ ψ => .and (φ.map f) (ψ.map f)
  | .until I φ ψ => .until (I.map f) (φ.map f) (ψ.map f)

@[simp] theorem atoms_toFormula (φ : Expr α) (θ : α → ℝ) :
    STL.atoms (φ.toFormula θ) = φ.atoms := by
  induction φ <;> simp_all [toFormula, atoms, STL.atoms]

theorem toFormula_map_congr (φ : Expr α) (f : α → β) (θ : β → ℝ) (η : α → ℝ)
    (h : ∀ a ∈ φ.params, θ (f a) = η a) : (φ.map f).toFormula θ = φ.toFormula η := by
  induction φ with
  | atom p | top => rfl
  | neg φ ih => exact congrArg STL.Formula.neg (ih h)
  | and φ ψ ih ih' =>
      simp only [map, toFormula]
      rw [ih (fun a ha => h a (by simp [params, ha])), ih' (fun a ha => h a (by simp [params, ha]))]
  | «until» I φ ψ ih ih' =>
      simp only [map, toFormula]
      rw [Delay.toSet_map_congr I f θ η (fun a ha => h a (by simp [params, ha])),
        ih (fun a ha => h a (by simp [params, ha])), ih' (fun a ha => h a (by simp [params, ha]))]

theorem rational (φ : Expr α) (θ : α → ℚ) (hθ : ∀ a, 0 ≤ θ a) :
    STL.RationalIntervals.UsesIntervals (φ.toFormula (fun a => (θ a : ℝ))) := by
  induction φ with
  | atom p | top => simp [STL.RationalIntervals.UsesIntervals, toFormula, STL.Formula.delays]
  | neg φ ih => exact ih
  | and φ ψ ih ih' =>
      intro I hI
      rcases List.mem_append.mp hI with hI | hI
      · exact ih I hI
      · exact ih' I hI
  | «until» J φ ψ ih ih' =>
      intro I hI
      rcases List.mem_cons.mp hI with rfl | hI
      · exact J.rational θ hθ
      · rcases List.mem_append.mp hI with hI | hI
        · exact ih I hI
        · exact ih' I hI

end Expr

end STL.RealIntervals
