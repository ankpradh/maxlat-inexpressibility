module

public import Common.LinearArithmetic.Transfer
public import Lean.Elab.Tactic.Omega

/-!
# Linear-arithmetic formula constructors

Boolean connectives, affine comparisons, finite conjunctions and
disjunctions, and blocks of existentially quantified variables support
the reduction of finite-word temporal satisfaction to linear arithmetic.
-/

@[expose] public section

namespace Common.LinearArithmetic

noncomputable section

attribute [local instance] Classical.propDecidable

variable {K : Type} [Field K] [LinearOrder K]

namespace Term

def lift (t : Term n) : Term (n + 1) := ⟨t.constant, Fin.cons 0 t.coeff⟩

omit [LinearOrder K] in

@[simp] theorem eval_lift (t : Term n) (x : K) (v : Fin n → K) :
    t.lift.eval (Fin.cons x v) = t.eval v := by
  rw [eval_cons]
  simp only [lift, Fin.cons_zero, Rat.cast_zero, zero_mul, zero_add]
  rfl

end Term

namespace Formula

def top (n : ℕ) : Formula n := .atom ⟨false, Term.zero n⟩

def bot (n : ℕ) : Formula n := .neg (top n)

def truth (n : ℕ) (p : Prop) : Formula n := if p then top n else bot n

def or (φ ψ : Formula n) : Formula n := .neg (.and (.neg φ) (.neg ψ))

def implies (φ ψ : Formula n) : Formula n := .or (.neg φ) ψ

def iff (φ ψ : Formula n) : Formula n := .and (implies φ ψ) (implies ψ φ)

def lt (s t : Term n) : Formula n := .atom ⟨true, t.sub s⟩

def le (s t : Term n) : Formula n := .atom ⟨false, t.sub s⟩

def eq (s t : Term n) : Formula n := .and (le s t) (le t s)

def all (φ : Formula (n + 1)) : Formula n := .neg (.ex (.neg φ))

@[simp] theorem holds_top (n : ℕ) (v : Fin n → K) : (top n).Holds v := by
  simp [top, Holds, Atom.Holds, Rel]

@[simp] theorem holds_bot (n : ℕ) (v : Fin n → K) : ¬(bot n).Holds v := by simp [bot, Holds]

@[simp] theorem holds_truth (n : ℕ) (p : Prop) (v : Fin n → K) : (truth n p).Holds v ↔ p := by
  by_cases h : p <;> simp [truth, h]

@[simp] theorem holds_or (φ ψ : Formula n) (v : Fin n → K) :
    (or φ ψ).Holds v ↔ φ.Holds v ∨ ψ.Holds v := by
  simp only [or, Holds, not_and_or, not_not]

@[simp] theorem holds_implies (φ ψ : Formula n) (v : Fin n → K) :
    (implies φ ψ).Holds v ↔ (φ.Holds v → ψ.Holds v) := by
  simp [implies, holds_or, Holds, imp_iff_not_or]

@[simp] theorem holds_iff (φ ψ : Formula n) (v : Fin n → K) :
    (iff φ ψ).Holds v ↔ (φ.Holds v ↔ ψ.Holds v) := by
  simp only [iff, Holds, holds_implies]
  exact iff_def.symm

variable [IsStrictOrderedRing K] in

@[simp] theorem holds_lt (s t : Term n) (v : Fin n → K) :
    (lt s t).Holds v ↔ s.eval v < t.eval v := by
  simp only [lt, Holds, Atom.Holds, Rel, ite_true, Term.eval_sub]
  exact sub_pos

variable [IsStrictOrderedRing K] in

@[simp] theorem holds_le (s t : Term n) (v : Fin n → K) :
    (le s t).Holds v ↔ s.eval v ≤ t.eval v := by
  simp only [le, Holds, Atom.Holds, Rel, Bool.false_eq_true, ite_false, Term.eval_sub]
  exact sub_nonneg

variable [IsStrictOrderedRing K] in

@[simp] theorem holds_eq (s t : Term n) (v : Fin n → K) :
    (eq s t).Holds v ↔ s.eval v = t.eval v := by
  simp only [eq, Holds, holds_le]
  exact le_antisymm_iff.symm

@[simp] theorem holds_all (φ : Formula (n + 1)) (v : Fin n → K) :
    (all φ).Holds v ↔ ∀ x : K, φ.Holds (Fin.cons x v) := by
  simp [all, Holds]

def allList : List (Formula n) → Formula n
  | [] => top n
  | φ :: φs => .and φ (allList φs)

def anyList : List (Formula n) → Formula n
  | [] => bot n
  | φ :: φs => .or φ (anyList φs)

@[simp] theorem holds_allList (φs : List (Formula n)) (v : Fin n → K) :
    (allList φs).Holds v ↔ ∀ φ ∈ φs, φ.Holds v := by
  induction φs with
  | nil => simp [allList]
  | cons φ φs ih => simp [allList, Holds, ih]

@[simp] theorem holds_anyList (φs : List (Formula n)) (v : Fin n → K) :
    (anyList φs).Holds v ↔ ∃ φ ∈ φs, φ.Holds v := by
  induction φs with
  | nil => simp [anyList]
  | cons φ φs ih => simp [anyList, holds_or, ih]

def allFinite {ι : Type} [Fintype ι] (f : ι → Formula n) : Formula n :=
  allList (Finset.univ.toList.map f)

def anyFinite {ι : Type} [Fintype ι] (f : ι → Formula n) : Formula n :=
  anyList (Finset.univ.toList.map f)

@[simp] theorem holds_allFinite {ι : Type} [Fintype ι] (f : ι → Formula n) (v : Fin n → K) :
    (allFinite f).Holds v ↔ ∀ i, (f i).Holds v := by
  simp [allFinite]

@[simp] theorem holds_anyFinite {ι : Type} [Fintype ι] (f : ι → Formula n) (v : Fin n → K) :
    (anyFinite f).Holds v ↔ ∃ i, (f i).Holds v := by
  simp [anyFinite]

end Formula

def prepend : {m : ℕ} → (Fin m → K) → (Fin n → K) → (Fin (n + m) → K)
  | 0, _, v => v
  | _ + 1, w, v => Fin.cons (w 0) (prepend (fun i => w i.succ) v)

def headIndex (i : Fin m) : Fin (n + m) := ⟨i.val, by omega⟩

def tailIndex (i : Fin n) : Fin (n + m) := ⟨m + i.val, by omega⟩

omit [Field K] [LinearOrder K] in

@[simp] theorem prepend_head (w : Fin m → K) (v : Fin n → K) (i : Fin m) :
    prepend w v (headIndex i) = w i := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact ih (fun i => w i.succ) i

omit [Field K] [LinearOrder K] in

@[simp] theorem prepend_tail (w : Fin m → K) (v : Fin n → K) (i : Fin n) :
    prepend w v (tailIndex i) = v i := by
  induction m with
  | zero => simp [prepend, tailIndex]
  | succ m ih =>
      have he : (tailIndex i : Fin (n + (m + 1))) = (tailIndex (m:=m) i).succ := by
        apply Fin.ext
        dsimp [tailIndex]
        omega
      rw [he]
      exact ih (fun i => w i.succ)

def Formula.exN : (m : ℕ) → Formula (n + m) → Formula n
  | 0, φ => φ
  | m + 1, φ => exN m (.ex φ)

theorem Formula.holds_exN (m : ℕ) (φ : Formula (n + m)) (v : Fin n → K) :
    (exN m φ).Holds v ↔ ∃ w : Fin m → K, φ.Holds (prepend w v) := by
  induction m with
  | zero =>
      simp only [exN, prepend]
      exact ⟨fun h => ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ => h⟩
  | succ m ih =>
      rw [exN, ih]
      simp only [Holds]
      constructor
      · rintro ⟨w, x, h⟩
        exact ⟨Fin.cons x w, h⟩
      · rintro ⟨w, h⟩
        exact ⟨fun i => w i.succ, w 0, h⟩

end

end Common.LinearArithmetic
