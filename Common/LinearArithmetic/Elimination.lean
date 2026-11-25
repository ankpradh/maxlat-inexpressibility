module

public import Common.LinearArithmetic.Basic

/-!
# Elimination of one linear-arithmetic quantifier

Constraints are partitioned by the sign of the eliminated coefficient.
Comparing each lower bound with each upper bound gives an equivalent
quantifier-free conjunction.
-/

@[expose] public section

namespace Common.LinearArithmetic

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

structure Atom (n : ℕ) where
  strict : Bool
  term : Term n

namespace Atom

def Holds (a : Atom n) (v : Fin n → K) : Prop := Rel a.strict 0 (a.term.eval v)

def opposite (a : Atom n) : Atom n := ⟨!a.strict, a.term.neg⟩

def tail (a : Atom (n + 1)) : Atom n := ⟨a.strict, a.term.tail⟩

def pair (l u : Atom (n + 1)) : Atom n :=
  ⟨l.strict || u.strict, u.term.bound.sub l.term.bound⟩

@[simp] theorem holds_opposite (a : Atom n) (v : Fin n → K) :
    a.opposite.Holds v ↔ ¬ a.Holds v := by
  cases a with | mk b t => cases b <;> simp [opposite, Holds, Rel]

omit [IsStrictOrderedRing K] in

theorem holds_zero {a : Atom (n + 1)} (ha : a.term.coeff 0 = 0) (x : K) (v : Fin n → K) :
    a.Holds (Fin.cons x v) ↔ a.tail.Holds v := by
  simp [Holds, Term.eval_cons, ha, tail]

theorem holds_pos {a : Atom (n + 1)} (ha : 0 < a.term.coeff 0) (x : K) (v : Fin n → K) :
    a.Holds (Fin.cons x v) ↔ Rel a.strict (a.term.bound.eval v) x := by
  have hc : (0 : K) < a.term.coeff 0 := by exact_mod_cast ha
  simp only [Holds, Term.eval_cons, Term.eval_bound]
  cases a.strict <;> simp only [Rel, Bool.false_eq_true, ite_false, ite_true]
  · rw [div_le_iff₀ hc]
    constructor <;> intro h <;> linarith
  · rw [div_lt_iff₀ hc]
    constructor <;> intro h <;> linarith

theorem holds_neg {a : Atom (n + 1)} (ha : a.term.coeff 0 < 0) (x : K) (v : Fin n → K) :
    a.Holds (Fin.cons x v) ↔ Rel a.strict x (a.term.bound.eval v) := by
  have hc : (a.term.coeff 0 : K) < 0 := by exact_mod_cast ha
  have he : -a.term.tail.eval v / (a.term.coeff 0 : K) =
      a.term.tail.eval v / -(a.term.coeff 0 : K) := by ring
  simp only [Holds, Term.eval_cons, Term.eval_bound, he]
  cases a.strict <;> simp only [Rel, Bool.false_eq_true, ite_false, ite_true]
  · rw [le_div_iff₀ (neg_pos.mpr hc)]
    constructor <;> intro h <;> linarith
  · rw [lt_div_iff₀ (neg_pos.mpr hc)]
    constructor <;> intro h <;> linarith

@[simp] theorem holds_pair (l u : Atom (n + 1)) (v : Fin n → K) :
    (pair l u).Holds v ↔ Rel (l.strict || u.strict) (l.term.bound.eval v) (u.term.bound.eval v) := by
  simp only [Holds, pair, Term.eval_sub]
  cases l.strict <;> cases u.strict <;> simp only [Bool.or_false, Bool.false_or, Bool.true_or, Rel,
    Bool.false_eq_true, ite_false, ite_true] <;> constructor <;> intro h <;> linarith

end Atom

abbrev Clause (n : ℕ) := List (Atom n)

def Clause.Holds (C : Clause n) (v : Fin n → K) : Prop := ∀ a ∈ C, a.Holds v

def lowers (C : Clause (n + 1)) : Clause (n + 1) := C.filter (fun a => 0 < a.term.coeff 0)

def uppers (C : Clause (n + 1)) : Clause (n + 1) := C.filter (fun a => a.term.coeff 0 < 0)

def zeros (C : Clause (n + 1)) : Clause (n + 1) := C.filter (fun a => a.term.coeff 0 = 0)

def eliminate (C : Clause (n + 1)) : Clause n :=
  (zeros C).map Atom.tail ++ (lowers C).flatMap (fun l => (uppers C).map (Atom.pair l))

theorem eliminate_correct (C : Clause (n + 1)) (v : Fin n → K) :
    (eliminate C).Holds v ↔ ∃ x : K, C.Holds (Fin.cons x v) := by
  classical
  have hz (a) : a ∈ zeros C ↔ a ∈ C ∧ a.term.coeff 0 = 0 := by simp [zeros]
  have hl (a) : a ∈ lowers C ↔ a ∈ C ∧ 0 < a.term.coeff 0 := by simp [lowers]
  have hu (a) : a ∈ uppers C ↔ a ∈ C ∧ a.term.coeff 0 < 0 := by simp [uppers]
  have hshape : (eliminate C).Holds v ↔
      (∀ a ∈ zeros C, a.tail.Holds v) ∧
      (∀ l ∈ lowers C, ∀ u ∈ uppers C,
        Rel (l.strict || u.strict) (l.term.bound.eval v) (u.term.bound.eval v)) := by
    simp only [Clause.Holds, eliminate, List.mem_append, List.mem_map, List.mem_flatMap]
    constructor
    · intro h
      constructor
      · intro a ha
        exact h a.tail (Or.inl ⟨a, ha, rfl⟩)
      · intro l hl u hu
        exact (Atom.holds_pair l u v).mp
          (h (Atom.pair l u) (Or.inr ⟨l, hl, u, hu, rfl⟩))
    · rintro ⟨hzero, hpair⟩ a (⟨b, hb, rfl⟩ | ⟨l, hl, u, hu, rfl⟩)
      · exact hzero b hb
      · exact (Atom.holds_pair l u v).mpr (hpair l hl u hu)
  rw [hshape]
  constructor
  · rintro ⟨hzero, hpair⟩
    let ls : List (BoundValue K) := (lowers C).map (fun a => (a.term.bound.eval v, a.strict))
    let us : List (BoundValue K) := (uppers C).map (fun a => (a.term.bound.eval v, a.strict))
    have hb : ∀ l ∈ ls, ∀ u ∈ us, Rel (l.2 || u.2) l.1 u.1 := by
      intro l hlm u hum
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hlm
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hum
      exact hpair a ha b hb
    obtain ⟨x, hlo, hup⟩ := (exists_bounds ls us).mpr hb
    refine ⟨x, ?_⟩
    intro a ha
    rcases lt_trichotomy (a.term.coeff 0) 0 with hneg | hzero' | hpos
    · apply (Atom.holds_neg hneg x v).mpr
      exact hup _ (List.mem_map.mpr ⟨a, (hu a).mpr ⟨ha, hneg⟩, rfl⟩)
    · exact (Atom.holds_zero hzero' x v).mpr (hzero a ((hz a).mpr ⟨ha, hzero'⟩))
    · apply (Atom.holds_pos hpos x v).mpr
      exact hlo _ (List.mem_map.mpr ⟨a, (hl a).mpr ⟨ha, hpos⟩, rfl⟩)
  · rintro ⟨x, hx⟩
    constructor
    · intro a ha
      exact (Atom.holds_zero ((hz a).mp ha).2 x v).mp (hx a ((hz a).mp ha).1)
    · intro l hlm u hum
      have hlo := (Atom.holds_pos ((hl l).mp hlm).2 x v).mp (hx l ((hl l).mp hlm).1)
      have hup := (Atom.holds_neg ((hu u).mp hum).2 x v).mp (hx u ((hu u).mp hum).1)
      cases hb : l.strict <;> cases hc : u.strict <;>
        simp only [Rel, hb, hc, Bool.or_false, Bool.false_or, Bool.true_or,
          Bool.false_eq_true, ite_false, ite_true] at hlo hup ⊢ <;> linarith

end Common.LinearArithmetic
