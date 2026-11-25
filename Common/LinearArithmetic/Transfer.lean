module

public import Common.LinearArithmetic.Elimination
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.BigOperators

/-!
# Quantifier elimination and rational-to-real transfer

Boolean formulas are converted to disjunctive normal form, and existential
quantifiers are eliminated clause by clause. The resulting arithmetic
formula has the same interpretation over rational and real valuations.
-/

@[expose] public section

namespace Common.LinearArithmetic

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

abbrev DNF (n : ℕ) := List (Clause n)

namespace DNF

def Holds (D : DNF n) (v : Fin n → K) : Prop := ∃ C ∈ D, C.Holds v

def conj (D E : DNF n) : DNF n := D.flatMap (fun C => E.map (fun B => C ++ B))

def negateClause (C : Clause n) : DNF n := C.map (fun a => [a.opposite])

def negate : DNF n → DNF n
  | [] => [[]]
  | C :: D => conj (negateClause C) (negate D)

omit [IsStrictOrderedRing K] in

theorem holds_conj (D E : DNF n) (v : Fin n → K) :
    (conj D E).Holds v ↔ D.Holds v ∧ E.Holds v := by
  simp only [Holds, conj, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨C, hC, B, hB, rfl⟩, h⟩
    exact ⟨⟨C, hC, fun a ha => h a (by simp [ha])⟩,
      ⟨B, hB, fun a ha => h a (by simp [ha])⟩⟩
  · rintro ⟨⟨C, hC, h⟩, ⟨B, hB, h'⟩⟩
    refine ⟨C ++ B, ⟨C, hC, B, hB, rfl⟩, ?_⟩
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h a ha
    · exact h' a ha

theorem holds_negateClause (C : Clause n) (v : Fin n → K) :
    (negateClause C).Holds v ↔ ¬ C.Holds v := by
  classical
  simp only [Holds, negateClause, List.mem_map]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, h⟩ hall
    exact (Atom.holds_opposite a v).mp (h a.opposite (by simp)) (hall a ha)
  · intro h
    obtain ⟨a, ha, hn⟩ : ∃ a ∈ C, ¬ a.Holds v := by
      simpa only [Clause.Holds, not_forall, not_imp, exists_prop] using h
    exact ⟨[a.opposite], ⟨a, ha, rfl⟩, by simpa [Clause.Holds] using hn⟩

theorem holds_negate (D : DNF n) (v : Fin n → K) :
    (negate D).Holds v ↔ ¬ D.Holds v := by
  induction D with
  | nil => simp [Holds, negate, Clause.Holds]
  | cons C D ih =>
      rw [negate, holds_conj, holds_negateClause, ih]
      simp only [Holds, List.mem_cons, exists_eq_or_imp]
      exact not_or.symm

end DNF

inductive Formula : ℕ → Type
  | atom (a : Atom n) : Formula n
  | neg (φ : Formula n) : Formula n
  | and (φ ψ : Formula n) : Formula n
  | ex (φ : Formula (n + 1)) : Formula n

namespace Formula

def Holds : Formula n → (Fin n → K) → Prop
  | .atom a, v => a.Holds v
  | .neg φ, v => ¬ φ.Holds v
  | .and φ ψ, v => φ.Holds v ∧ ψ.Holds v
  | .ex φ, v => ∃ x : K, φ.Holds (Fin.cons x v)

def qe : Formula n → DNF n
  | .atom a => [[a]]
  | .neg φ => DNF.negate φ.qe
  | .and φ ψ => DNF.conj φ.qe ψ.qe
  | .ex φ => φ.qe.map eliminate

theorem qe_correct (φ : Formula n) (v : Fin n → K) : φ.qe.Holds v ↔ φ.Holds v := by
  induction φ with
  | atom a => simp [qe, DNF.Holds, Clause.Holds, Holds]
  | neg φ ih => exact (DNF.holds_negate _ v).trans (not_congr (ih v))
  | and φ ψ ih ih' => exact (DNF.holds_conj _ _ v).trans (and_congr (ih v) (ih' v))
  | ex φ ih =>
      simp only [qe, DNF.Holds, List.mem_map, Holds]
      constructor
      · rintro ⟨_, ⟨C, hC, rfl⟩, h⟩
        obtain ⟨x, hx⟩ := (eliminate_correct C v).mp h
        exact ⟨x, (ih (Fin.cons x v)).mp ⟨C, hC, hx⟩⟩
      · rintro ⟨x, hx⟩
        obtain ⟨C, hC, h⟩ := (ih (Fin.cons x v)).mpr hx
        exact ⟨eliminate C, ⟨C, hC, rfl⟩, (eliminate_correct C v).mpr ⟨x, h⟩⟩

end Formula

theorem Term.eval_rat (t : Term n) (v : Fin n → ℚ) :
    t.eval (fun i => (v i : ℝ)) = ((t.eval v : ℚ) : ℝ) := by simp [Term.eval]

theorem Atom.holds_rat (a : Atom n) (v : Fin n → ℚ) :
    a.Holds (fun i => (v i : ℝ)) ↔ a.Holds v := by
  simp only [Atom.Holds, Term.eval_rat]
  cases a.strict <;> simp [Rel]

theorem DNF.holds_rat (D : DNF n) (v : Fin n → ℚ) :
    D.Holds (fun i => (v i : ℝ)) ↔ D.Holds v := by
  simp only [DNF.Holds, Clause.Holds, Atom.holds_rat]

theorem holds_rat (φ : Formula n) (v : Fin n → ℚ) :
    φ.Holds (fun i => (v i : ℝ)) ↔ φ.Holds v :=
  (Formula.qe_correct φ _).symm.trans ((DNF.holds_rat _ _).trans (Formula.qe_correct φ _))

def closeAll : {n : ℕ} → Formula n → Formula 0
  | 0, φ => φ
  | _ + 1, φ => closeAll (.neg (.ex (.neg φ)))

omit [IsStrictOrderedRing K] in

theorem holds_closeAll (φ : Formula n) :
    (closeAll φ).Holds (fun i : Fin 0 => (Fin.elim0 i : K)) ↔ ∀ v : Fin n → K, φ.Holds v := by
  induction n with
  | zero =>
      simp only [closeAll]
      constructor
      · intro h v
        convert h using 1
      · intro h; exact h _
  | succ n ih =>
      rw [closeAll, ih]
      simp only [Formula.Holds, not_exists, not_not]
      constructor
      · intro h v
        have hv : Fin.cons (v 0) (fun i => v i.succ) = v := by ext i; exact Fin.cases rfl (fun _ => rfl) i
        simpa only [hv] using h (fun i => v i.succ) (v 0)
      · intro h v x
        exact h (Fin.cons x v)

theorem forall_rat_implies_forall_real (φ : Formula n)
    (h : ∀ v : Fin n → ℚ, φ.Holds (fun i => (v i : ℝ))) :
    ∀ v : Fin n → ℝ, φ.Holds v := by
  have hQ : ∀ v : Fin n → ℚ, φ.Holds v := fun v => (holds_rat φ v).mp (h v)
  have hclosedQ := (holds_closeAll φ).mpr hQ
  have hclosedR := (holds_rat (closeAll φ) (fun i => Fin.elim0 i)).mpr hclosedQ
  apply (holds_closeAll φ).mp
  convert hclosedR using 1

end Common.LinearArithmetic
