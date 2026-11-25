module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Rational affine terms and finite systems of bounds

The terms are interpreted in ordered fields. Finite lower and upper bounds
are satisfiable exactly when each lower bound is compatible with every
upper bound, including strict and non-strict endpoints.
-/

@[expose] public section

namespace Common.LinearArithmetic

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Rel (strict : Bool) (x y : K) : Prop := if strict then x < y else x ≤ y

omit [Field K] [IsStrictOrderedRing K] in

theorem Rel.le {b : Bool} {x y : K} (h : Rel b x y) : x ≤ y := by
  cases b with
  | false => exact h
  | true => exact (show x < y from h).le

omit [Field K] [IsStrictOrderedRing K] in

theorem Rel.of_lt (b : Bool) {x y : K} (h : x < y) : Rel b x y := by
  cases b <;> simp_all [Rel, le_of_lt]

abbrev BoundValue (K : Type) := K × Bool

theorem exists_bounds (ls us : List (BoundValue K)) :
    (∃ x : K, (∀ l ∈ ls, Rel l.2 l.1 x) ∧ (∀ u ∈ us, Rel u.2 x u.1)) ↔
      ∀ l ∈ ls, ∀ u ∈ us, Rel (l.2 || u.2) l.1 u.1 := by
  classical
  constructor
  · rintro ⟨x, hl, hu⟩ l hlm u hum
    have h₁ := hl l hlm
    have h₂ := hu u hum
    rcases l with ⟨a, b⟩
    rcases u with ⟨c, d⟩
    cases b <;> cases d <;> dsimp [Rel] at * <;> linarith
  · intro hp
    by_cases hl : ls = []
    · subst ls
      by_cases hu : us = []
      · subst us; exact ⟨0, by simp⟩
      · have hne : us.toFinset.Nonempty := by
          cases us with
          | nil => contradiction
          | cons u us => exact ⟨u, by simp⟩
        obtain ⟨u₀, hu₀, hmin⟩ := us.toFinset.exists_max_image (fun u => -u.1) hne
        have hum : u₀ ∈ us := by simpa using hu₀
        refine ⟨u₀.1 - 1, by simp, ?_⟩
        intro u hu
        have hle := hmin u (by simpa using hu)
        apply Rel.of_lt
        linarith
    · have hne : ls.toFinset.Nonempty := by
        cases ls with
        | nil => contradiction
        | cons l ls => exact ⟨l, by simp⟩
      obtain ⟨l₀, hl₀, hmax⟩ := ls.toFinset.exists_max_image Prod.fst hne
      have hlm : l₀ ∈ ls := by simpa using hl₀
      by_cases hu : us = []
      · subst us
        refine ⟨l₀.1 + 1, ?_, by simp⟩
        intro l hl
        have hle := hmax l (by simpa using hl)
        apply Rel.of_lt
        linarith
      · have hne : us.toFinset.Nonempty := by
          cases us with
          | nil => contradiction
          | cons u us => exact ⟨u, by simp⟩
        obtain ⟨u₀, hu₀, hmin⟩ := us.toFinset.exists_max_image (fun u => -u.1) hne
        have hum : u₀ ∈ us := by simpa using hu₀
        have hLU := (hp l₀ hlm u₀ hum).le
        by_cases hlt : l₀.1 < u₀.1
        · refine ⟨(l₀.1 + u₀.1) / 2, ?_, ?_⟩
          · intro l hl
            have hle := hmax l (by simpa using hl)
            apply Rel.of_lt
            linarith
          · intro u hu
            have hle := hmin u (by simpa using hu)
            apply Rel.of_lt
            linarith
        · have heq : l₀.1 = u₀.1 := le_antisymm hLU (le_of_not_gt hlt)
          refine ⟨l₀.1, ?_, ?_⟩
          · intro l hl
            have hle := hmax l (by simpa using hl)
            have hpair := hp l hl u₀ hum
            cases hb : l.2
            · simpa [Rel, hb] using hle
            · simpa [Rel, hb, ←heq] using hpair
          · intro u hu
            have hle := hmin u (by simpa using hu)
            have hpair := hp l₀ hlm u hu
            cases hb : u.2
            · simp only [Rel, Bool.false_eq_true, ite_false]
              linarith
            · simpa [Rel, hb] using hpair

structure Term (n : ℕ) where
  constant : ℚ
  coeff : Fin n → ℚ

namespace Term

def eval (t : Term n) (v : Fin n → K) : K :=
  (t.constant : K) + ∑ i, (t.coeff i : K) * v i

def zero (n : ℕ) : Term n := ⟨0, fun _ => 0⟩

def const (n : ℕ) (q : ℚ) : Term n := ⟨q, fun _ => 0⟩

def var (i : Fin n) : Term n := ⟨0, fun j => if j = i then 1 else 0⟩

def add (s t : Term n) : Term n := ⟨s.constant + t.constant, fun i => s.coeff i + t.coeff i⟩

def scale (q : ℚ) (t : Term n) : Term n := ⟨q * t.constant, fun i => q * t.coeff i⟩

def neg (t : Term n) : Term n := scale (-1) t

def sub (s t : Term n) : Term n := add s t.neg

def tail (t : Term (n + 1)) : Term n := ⟨t.constant, fun i => t.coeff i.succ⟩

def bound (t : Term (n + 1)) : Term n := scale (-1 / t.coeff 0) t.tail

omit [LinearOrder K] [IsStrictOrderedRing K] in

@[simp] theorem eval_zero (n : ℕ) (v : Fin n → K) : (zero n).eval v = 0 := by
  simp [eval, zero]

omit [LinearOrder K] [IsStrictOrderedRing K] in

@[simp] theorem eval_const (n : ℕ) (q : ℚ) (v : Fin n → K) : (const n q).eval v = q := by
  simp [eval, const]

omit [LinearOrder K] [IsStrictOrderedRing K] in

@[simp] theorem eval_var (i : Fin n) (v : Fin n → K) : (var i).eval v = v i := by
  classical
  simp [eval, var, apply_ite, ite_mul]

@[simp] theorem eval_add (s t : Term n) (v : Fin n → K) :
    (add s t).eval v = s.eval v + t.eval v := by
  simp only [eval, add, Rat.cast_add, add_mul, Finset.sum_add_distrib]
  ring

@[simp] theorem eval_scale (q : ℚ) (t : Term n) (v : Fin n → K) :
    (scale q t).eval v = (q : K) * t.eval v := by
  simp only [eval, scale, Rat.cast_mul, mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

@[simp] theorem eval_neg (t : Term n) (v : Fin n → K) : t.neg.eval v = -t.eval v := by
  simp [neg]

@[simp] theorem eval_sub (s t : Term n) (v : Fin n → K) :
    (sub s t).eval v = s.eval v - t.eval v := by simp [sub, sub_eq_add_neg]

omit [LinearOrder K] [IsStrictOrderedRing K] in

theorem eval_cons (t : Term (n + 1)) (x : K) (v : Fin n → K) :
    t.eval (Fin.cons x v) = (t.coeff 0 : K) * x + t.tail.eval v := by
  simp only [eval, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, tail]
  ring

@[simp] theorem eval_bound (t : Term (n + 1)) (v : Fin n → K) :
    t.bound.eval v = -t.tail.eval v / (t.coeff 0 : K) := by
  simp only [bound, eval_scale, Rat.cast_div, Rat.cast_neg, Rat.cast_one]
  ring

end Term

end Common.LinearArithmetic
