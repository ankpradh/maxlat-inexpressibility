module

public import LHA.Core.LHAInvariantRemoval

/-!
# Polyhedral invariants

Conjunctions of linear equalities and strict or non-strict half-spaces are
convex along every constant-slope segment.  These are the standard location
invariants of linear hybrid and stopwatch automata.
-/

@[expose] public section

namespace LHA.Core

noncomputable section

theorem LinearExpression.eval_advance [Fintype Var]
    (e : LinearExpression Var) (v slope : LHValuation Var) (u : ℝ) :
    e.eval (advanceAtSlope v slope u) = e.eval v + u * e.eval slope := by
  simp only [LinearExpression.eval, advanceAtSlope, mul_add,
    Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  ring

theorem affine_segment_le {a r d u k : ℝ}
    (hd : 0 ≤ d) (hu0 : 0 ≤ u) (hud : u ≤ d)
    (hstart : a ≤ k) (hend : a + d * r ≤ k) :
    a + u * r ≤ k := by
  by_cases hr : 0 ≤ r
  · have hur : u * r ≤ d * r := mul_le_mul_of_nonneg_right hud hr
    linarith
  · have hr' : r ≤ 0 := le_of_not_ge hr
    have hur : u * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu0 hr'
    linarith

theorem affine_segment_lt {a r d u k : ℝ}
    (hd : 0 ≤ d) (hu0 : 0 ≤ u) (hud : u ≤ d)
    (hstart : a < k) (hend : a + d * r < k) :
    a + u * r < k := by
  by_cases hr : 0 ≤ r
  · have hur : u * r ≤ d * r := mul_le_mul_of_nonneg_right hud hr
    linarith
  · have hr' : r ≤ 0 := le_of_not_ge hr
    have hur : u * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu0 hr'
    linarith

theorem affine_segment_ge {a r d u k : ℝ}
    (hd : 0 ≤ d) (hu0 : 0 ≤ u) (hud : u ≤ d)
    (hstart : k ≤ a) (hend : k ≤ a + d * r) :
    k ≤ a + u * r := by
  by_cases hr : 0 ≤ r
  · have hur : 0 ≤ u * r := mul_nonneg hu0 hr
    linarith
  · have hr' : r ≤ 0 := le_of_not_ge hr
    have hur : d * r ≤ u * r := mul_le_mul_of_nonpos_right hud hr'
    linarith

theorem affine_segment_gt {a r d u k : ℝ}
    (hd : 0 ≤ d) (hu0 : 0 ≤ u) (hud : u ≤ d)
    (hstart : k < a) (hend : k < a + d * r) :
    k < a + u * r := by
  by_cases hr : 0 ≤ r
  · have hur : 0 ≤ u * r := mul_nonneg hu0 hr
    linarith
  · have hr' : r ≤ 0 := le_of_not_ge hr
    have hur : d * r ≤ u * r := mul_le_mul_of_nonpos_right hud hr'
    linarith

inductive PolyhedralConstraint [Fintype Var] :
    LinearConstraint Var → Prop where
  | truth : PolyhedralConstraint .truth
  | lt (e : LinearExpression Var) (k : ℝ) :
      PolyhedralConstraint (.lt e k)
  | eq (e : LinearExpression Var) (k : ℝ) :
      PolyhedralConstraint (.eq e k)
  | gt (e : LinearExpression Var) (k : ℝ) :
      PolyhedralConstraint (.gt e k)
  | le (e : LinearExpression Var) (k : ℝ) :
      PolyhedralConstraint (.not (.gt e k))
  | ge (e : LinearExpression Var) (k : ℝ) :
      PolyhedralConstraint (.not (.lt e k))
  | and {p q : LinearConstraint Var} :
      PolyhedralConstraint p → PolyhedralConstraint q →
      PolyhedralConstraint (.and p q)

theorem PolyhedralConstraint.endpoint
    [Fintype Var] {p : LinearConstraint Var}
    (hp : PolyhedralConstraint p) (v slope : LHValuation Var)
    (d u : ℝ) (hd : 0 ≤ d) (hu0 : 0 ≤ u) (hud : u ≤ d)
    (hstart : p.eval v)
    (hend : p.eval (advanceAtSlope v slope d)) :
    p.eval (advanceAtSlope v slope u) := by
  induction hp with
  | truth => trivial
  | lt e k =>
      simp only [LinearConstraint.eval] at hstart hend ⊢
      rw [e.eval_advance] at hend ⊢
      exact affine_segment_lt hd hu0 hud hstart hend
  | eq e k =>
      simp only [LinearConstraint.eval] at hstart hend ⊢
      rw [e.eval_advance] at hend ⊢
      apply le_antisymm
      · exact affine_segment_le hd hu0 hud hstart.le hend.le
      · exact affine_segment_ge hd hu0 hud hstart.ge hend.ge
  | gt e k =>
      simp only [LinearConstraint.eval] at hstart hend ⊢
      rw [e.eval_advance] at hend ⊢
      exact affine_segment_gt hd hu0 hud hstart hend
  | le e k =>
      simp only [LinearConstraint.eval, not_lt] at hstart hend ⊢
      rw [e.eval_advance] at hend ⊢
      exact affine_segment_le hd hu0 hud hstart hend
  | ge e k =>
      simp only [LinearConstraint.eval, not_lt] at hstart hend ⊢
      rw [e.eval_advance] at hend ⊢
      exact affine_segment_ge hd hu0 hud hstart hend
  | and hp hq ihp ihq =>
      exact ⟨ihp hstart.1 hend.1, ihq hstart.2 hend.2⟩

theorem polyhedralInvariants_endpointConvex [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (hpoly : ∀ q, PolyhedralConstraint (A.invariant q)) :
    EndpointConvexInvariants A := by
  intro q v slope d hd hslope hstart hend u hu0 hud
  exact (hpoly q).endpoint v slope d u hd hu0 hud hstart hend

theorem polyhedralLHA_not_defines_fixedMaxLat {d : ℕ}
    [Countable EdgeId]
    (A : LinearHybridAutomaton Loc (Fin d)
      Common.Labels.QueueLabel EdgeId)
    (hpoly : ∀ q, PolyhedralConstraint (A.invariant q))
    (δ : ℝ) (hδ : 0 < δ) :
    ¬ DefinesStrictScheduleMaxLat A δ :=
  convexLHA_not_defines_fixedMaxLat A
    (polyhedralInvariants_endpointConvex A hpoly) δ hδ

end

end LHA.Core
