import LHA.General.SegmentEncoding

/-!
# Finite convex decomposition of unrestricted linear invariants

Every invariant in the Cassez--Larsen grammar is a finite union of sets
defined by conjunctions of linear comparisons. Negations and strict
comparisons are included. This is a formula equivalence, not yet a
language-preserving transformation of an automaton.
-/

namespace LHA.General

open LHA.Core

noncomputable section

def conjunctionList (ps qs : List (LinearConstraint Var)) :
    List (LinearConstraint Var) :=
  ps.flatMap fun p => qs.map fun q => .and p q

def disjunctionMeaning [Fintype Var]
    (ps : List (LinearConstraint Var)) (v : LHValuation Var) : Prop :=
  ∃ p ∈ ps, p.eval v

theorem disjunctionMeaning_append [Fintype Var]
    (ps qs : List (LinearConstraint Var)) (v : LHValuation Var) :
    disjunctionMeaning (ps ++ qs) v ↔
      disjunctionMeaning ps v ∨ disjunctionMeaning qs v := by
  simp only [disjunctionMeaning, List.mem_append]
  constructor
  · rintro ⟨p, hp | hp, hv⟩
    · exact Or.inl ⟨p, hp, hv⟩
    · exact Or.inr ⟨p, hp, hv⟩
  · rintro (⟨p, hp, hv⟩ | ⟨p, hp, hv⟩)
    · exact ⟨p, Or.inl hp, hv⟩
    · exact ⟨p, Or.inr hp, hv⟩

theorem disjunctionMeaning_conjunctionList [Fintype Var]
    (ps qs : List (LinearConstraint Var)) (v : LHValuation Var) :
    disjunctionMeaning (conjunctionList ps qs) v ↔
      disjunctionMeaning ps v ∧ disjunctionMeaning qs v := by
  constructor
  · rintro ⟨r, hr, hv⟩
    obtain ⟨p, hp, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨q, hq, heq⟩ := List.mem_map.mp hr
    subst r
    exact ⟨⟨p, hp, hv.1⟩, ⟨q, hq, hv.2⟩⟩
  · rintro ⟨⟨p, hp, hvp⟩, ⟨q, hq, hvq⟩⟩
    refine ⟨.and p q, ?_, hvp, hvq⟩
    exact List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨q, hq, rfl⟩⟩

/-- Positive polarity represents the formula, negative polarity its complement. -/
def linearDNF (positive : Bool) :
    LinearConstraint Var → List (LinearConstraint Var)
  | .truth => if positive then [.truth] else []
  | .lt e c => if positive then [.lt e c] else [.not (.lt e c)]
  | .eq e c => if positive then [.eq e c] else [.lt e c, .gt e c]
  | .gt e c => if positive then [.gt e c] else [.not (.gt e c)]
  | .not p => linearDNF (!positive) p
  | .and p q => if positive then
      conjunctionList (linearDNF true p) (linearDNF true q)
    else linearDNF false p ++ linearDNF false q
  | .or p q => if positive then
      linearDNF true p ++ linearDNF true q
    else conjunctionList (linearDNF false p) (linearDNF false q)

theorem linearDNF_eval [Fintype Var]
    (p : LinearConstraint Var) (v : LHValuation Var) (positive : Bool) :
    disjunctionMeaning (linearDNF positive p) v ↔
      if positive then p.eval v else ¬ p.eval v := by
  classical
  induction p generalizing positive with
  | truth => cases positive <;> simp [linearDNF, disjunctionMeaning,
      LinearConstraint.eval]
  | lt e c => cases positive <;> simp [linearDNF, disjunctionMeaning,
      LinearConstraint.eval]
  | eq e c =>
      cases positive
      · simp only [linearDNF, Bool.false_eq_true, ↓reduceIte,
          disjunctionMeaning, List.mem_cons, List.not_mem_nil, or_false,
          exists_eq_or_imp, exists_eq_left, LinearConstraint.eval]
        constructor
        · rintro (h | h)
          · exact ne_of_lt h
          · exact ne_of_gt h
        · intro h
          rcases lt_trichotomy (e.eval v) c with hlt | heq | hgt
          · exact Or.inl hlt
          · exact False.elim (h heq)
          · exact Or.inr hgt
      · simp [linearDNF, disjunctionMeaning, LinearConstraint.eval]
  | gt e c => cases positive <;> simp [linearDNF, disjunctionMeaning,
      LinearConstraint.eval]
  | not p ih =>
      cases positive <;> simp [linearDNF, ih, LinearConstraint.eval]
  | and p q ihp ihq =>
      cases positive <;> simp [linearDNF, disjunctionMeaning_append,
        disjunctionMeaning_conjunctionList, ihp, ihq, LinearConstraint.eval];
        tauto
  | or p q ihp ihq =>
      cases positive <;> simp [linearDNF, disjunctionMeaning_append,
        disjunctionMeaning_conjunctionList, ihp, ihq, LinearConstraint.eval]

theorem conjunctionList_polyhedral [Fintype Var]
    {ps qs : List (LinearConstraint Var)}
    (hp : ∀ p ∈ ps, PolyhedralConstraint p)
    (hq : ∀ q ∈ qs, PolyhedralConstraint q) :
    ∀ r ∈ conjunctionList ps qs, PolyhedralConstraint r := by
  intro r hr
  obtain ⟨p, hpm, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨q, hqm, heq⟩ := List.mem_map.mp hr
  subst r
  exact .and (hp p hpm) (hq q hqm)

theorem linearDNF_polyhedral [Fintype Var]
    (p : LinearConstraint Var) (positive : Bool) :
    ∀ q ∈ linearDNF positive p, PolyhedralConstraint q := by
  induction p generalizing positive with
  | truth =>
      cases positive <;> intro q hq
      · simp [linearDNF] at hq
      · simp [linearDNF] at hq
        subst q
        exact .truth
  | lt e c =>
      cases positive <;> intro q hq
      · simp [linearDNF] at hq
        subst q
        exact .ge e c
      · simp [linearDNF] at hq
        subst q
        exact .lt e c
  | eq e c =>
      cases positive <;> intro q hq
      · simp [linearDNF] at hq
        rcases hq with rfl | rfl
        · exact .lt e c
        · exact .gt e c
      · simp [linearDNF] at hq
        subst q
        exact .eq e c
  | gt e c =>
      cases positive <;> intro q hq
      · simp [linearDNF] at hq
        subst q
        exact .le e c
      · simp [linearDNF] at hq
        subst q
        exact .gt e c
  | not p ih => exact ih (!positive)
  | and p q ihp ihq =>
      cases positive
      · intro r hr
        simp only [linearDNF, Bool.false_eq_true, ↓reduceIte,
          List.mem_append] at hr
        exact hr.elim (ihp false r) (ihq false r)
      · exact conjunctionList_polyhedral (ihp true) (ihq true)
  | or p q ihp ihq =>
      cases positive
      · exact conjunctionList_polyhedral (ihp false) (ihq false)
      · intro r hr
        simp only [linearDNF, ↓reduceIte, List.mem_append] at hr
        exact hr.elim (ihp true r) (ihq true r)

theorem unrestricted_invariant_finite_convex_decomposition [Fintype Var]
    (p : LinearConstraint Var) :
    ∃ qs : List (LinearConstraint Var),
      (∀ q ∈ qs, PolyhedralConstraint q) ∧
      (∀ v, p.eval v ↔ ∃ q ∈ qs, q.eval v) := by
  refine ⟨linearDNF true p, linearDNF_polyhedral p true, ?_⟩
  intro v
  exact (linearDNF_eval p v true).symm

end

end LHA.General
