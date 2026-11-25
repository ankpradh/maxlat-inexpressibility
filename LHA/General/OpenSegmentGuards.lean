module

public import LHA.General.BooleanInvariants
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# Linear guards for convex constraints on open continuous segments

The endpoints of a piece may lie in other pieces of the original invariant.
Consequently, strict comparisons are checked on the open interior of a
segment, with the original invariant checked separately at its endpoints.
For an affine trajectory, these open-interior checks are Boolean combinations
of linear endpoint comparisons.
-/

@[expose] public section

namespace LHA.General

open LHA.Core

noncomputable section

theorem affine_open_le_iff (a r c : ℝ) :
    (∀ u : ℝ, 0 < u → u < 1 → a + u * r ≤ c) ↔
      a ≤ c ∧ a + r ≤ c := by
  constructor
  · intro h
    have hclosed : IsClosed {u : ℝ | a + u * r ≤ c} :=
      isClosed_le (continuous_const.add (continuous_id.mul continuous_const))
        continuous_const
    have hs : Set.Ioo (0 : ℝ) 1 ⊆ {u : ℝ | a + u * r ≤ c} :=
      fun u hu => h u hu.1 hu.2
    have hc := closure_minimal hs hclosed
    have h0 : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
      simp
    have h1 : (1 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
      simp
    exact ⟨by simpa using hc h0, by simpa using hc h1⟩
  · rintro ⟨h0, h1⟩ u hu0 hu1
    exact affine_segment_le zero_le_one hu0.le hu1.le h0 (by simpa using h1)

theorem affine_open_lt_iff (a r c : ℝ) :
    (∀ u : ℝ, 0 < u → u < 1 → a + u * r < c) ↔
      a ≤ c ∧ a + r ≤ c ∧ (a < c ∨ a + r < c) := by
  constructor
  · intro h
    obtain ⟨h0, h1⟩ := (affine_open_le_iff a r c).mp
      (fun u hu0 hu1 => (h u hu0 hu1).le)
    refine ⟨h0, h1, ?_⟩
    have hm := h (1 / 2) (by norm_num) (by norm_num)
    by_cases hc : a < c
    · exact Or.inl hc
    · right
      have heq : a = c := le_antisymm h0 (le_of_not_gt hc)
      nlinarith
  · rintro ⟨h0, h1, hstrict⟩ u hu0 hu1
    rcases hstrict with hstrict | hstrict
    · have hprod : 0 < (1 - u) * (c - a) :=
        mul_pos (sub_pos.mpr hu1) (sub_pos.mpr hstrict)
      have hother : 0 ≤ u * (c - (a + r)) :=
        mul_nonneg hu0.le (sub_nonneg.mpr h1)
      nlinarith
    · have hprod : 0 < u * (c - (a + r)) :=
        mul_pos hu0 (sub_pos.mpr hstrict)
      have hother : 0 ≤ (1 - u) * (c - a) :=
        mul_nonneg (sub_nonneg.mpr hu1.le) (sub_nonneg.mpr h0)
      nlinarith

theorem affine_open_eq_iff (a r c : ℝ) :
    (∀ u : ℝ, 0 < u → u < 1 → a + u * r = c) ↔
      a = c ∧ a + r = c := by
  constructor
  · intro h
    have hle := (affine_open_le_iff a r c).mp
      (fun u hu0 hu1 => (h u hu0 hu1).le)
    have hge := (affine_open_le_iff (-a) (-r) (-c)).mp
      (fun u hu0 hu1 => by have he := h u hu0 hu1; linarith)
    constructor <;> linarith [hle.1, hle.2, hge.1, hge.2]
  · rintro ⟨h0, h1⟩ u _ _
    have hr : r = 0 := by linarith
    simp [hr, h0]

def endpointValuation (v z : LHValuation Var) : LHValuation (Bool × Var) :=
  fun i => if i.1 then v i.2 + z i.2 else v i.2

def _root_.LHA.Core.LinearExpression.atEndpoint
    (e : LinearExpression Var) (last : Bool) :
    LinearExpression (Bool × Var) where
  coefficient := fun i => if i.1 = last then e.coefficient i.2 else 0

theorem _root_.LHA.Core.LinearExpression.eval_atEndpoint [Fintype Var]
    (e : LinearExpression Var) (last : Bool) (v z : LHValuation Var) :
    (e.atEndpoint last).eval (endpointValuation v z) =
      if last then e.eval v + e.eval z else e.eval v := by
  cases last <;>
    simp [LinearExpression.atEndpoint, LinearExpression.eval,
      endpointValuation, Fintype.sum_prod_type,
      mul_add, Finset.sum_add_distrib]

theorem _root_.LHA.Core.LinearExpression.eval_change [Fintype Var]
    (e : LinearExpression Var) (v z : LHValuation Var) (u : ℝ) :
    e.eval (advanceByChange v z u) = e.eval v + u * e.eval z := by
  simp only [LinearExpression.eval, advanceByChange, mul_add,
    Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  ring

def openEndpointGuard : LinearConstraint Var → LinearConstraint (Bool × Var)
  | .lt e c => .and (.not (.gt (e.atEndpoint false) c))
      (.and (.not (.gt (e.atEndpoint true) c))
        (.or (.lt (e.atEndpoint false) c) (.lt (e.atEndpoint true) c)))
  | .eq e c => .and (.eq (e.atEndpoint false) c) (.eq (e.atEndpoint true) c)
  | .gt e c => .and (.not (.lt (e.atEndpoint false) c))
      (.and (.not (.lt (e.atEndpoint true) c))
        (.or (.gt (e.atEndpoint false) c) (.gt (e.atEndpoint true) c)))
  | .not (.gt e c) =>
      .and (.not (.gt (e.atEndpoint false) c)) (.not (.gt (e.atEndpoint true) c))
  | .not (.lt e c) =>
      .and (.not (.lt (e.atEndpoint false) c)) (.not (.lt (e.atEndpoint true) c))
  | .and p q => .and (openEndpointGuard p) (openEndpointGuard q)
  | _ => .truth

def InvariantOnOpenChange [Fintype Var]
    (p : LinearConstraint Var) (v z : LHValuation Var) : Prop :=
  ∀ u : ℝ, 0 < u → u < 1 → p.eval (advanceByChange v z u)

theorem openEndpointGuard_exact [Fintype Var]
    {p : LinearConstraint Var} (hp : PolyhedralConstraint p)
    (v z : LHValuation Var) :
    (openEndpointGuard p).eval (endpointValuation v z) ↔
      InvariantOnOpenChange p v z := by
  induction hp with
  | truth => simp [openEndpointGuard, LinearConstraint.eval,
      InvariantOnOpenChange]
  | lt e c =>
      simpa only [openEndpointGuard, LinearConstraint.eval,
        LinearExpression.eval_atEndpoint, Bool.false_eq_true, ↓reduceIte,
        not_lt, InvariantOnOpenChange, LinearExpression.eval_change] using
          (affine_open_lt_iff (e.eval v) (e.eval z) c).symm
  | eq e c =>
      simpa only [openEndpointGuard, LinearConstraint.eval,
        LinearExpression.eval_atEndpoint, Bool.false_eq_true, ↓reduceIte,
        InvariantOnOpenChange, LinearExpression.eval_change] using
          (affine_open_eq_iff (e.eval v) (e.eval z) c).symm
  | gt e c =>
      simp only [openEndpointGuard, LinearConstraint.eval,
        LinearExpression.eval_atEndpoint, Bool.false_eq_true, ↓reduceIte,
        not_lt, InvariantOnOpenChange, LinearExpression.eval_change]
      have h := affine_open_lt_iff (-e.eval v) (-e.eval z) (-c)
      constructor
      · rintro ⟨h0, h1, hs⟩ u hu0 hu1
        have hh := h.mpr ⟨by linarith, by linarith,
          hs.elim (fun hh => Or.inl (by linarith))
            (fun hh => Or.inr (by linarith))⟩ u hu0 hu1
        linarith
      · intro hh
        have hs := h.mp (fun u hu0 hu1 => by have hu := hh u hu0 hu1; linarith)
        refine ⟨by linarith [hs.1], by linarith [hs.2.1], ?_⟩
        exact hs.2.2.elim (fun hh => Or.inl (by linarith))
          (fun hh => Or.inr (by linarith))
  | le e c =>
      simpa only [openEndpointGuard, LinearConstraint.eval,
        LinearExpression.eval_atEndpoint, Bool.false_eq_true, ↓reduceIte,
        not_lt, InvariantOnOpenChange, LinearExpression.eval_change] using
          (affine_open_le_iff (e.eval v) (e.eval z) c).symm
  | ge e c =>
      simp only [openEndpointGuard, LinearConstraint.eval,
        LinearExpression.eval_atEndpoint, Bool.false_eq_true, ↓reduceIte,
        not_lt, InvariantOnOpenChange, LinearExpression.eval_change]
      have h := affine_open_le_iff (-e.eval v) (-e.eval z) (-c)
      constructor
      · rintro ⟨h0, h1⟩ u hu0 hu1
        have hh := h.mpr ⟨by linarith, by linarith⟩ u hu0 hu1
        linarith
      · intro hh
        have hs := h.mp (fun u hu0 hu1 => by have hu := hh u hu0 hu1; linarith)
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  | and hp hq ihp ihq =>
      simp only [openEndpointGuard, LinearConstraint.eval, ihp, ihq]
      constructor
      · rintro ⟨hp, hq⟩ u hu0 hu1
        exact ⟨hp u hu0 hu1, hq u hu0 hu1⟩
      · intro h
        exact ⟨fun u hu0 hu1 => (h u hu0 hu1).1,
          fun u hu0 hu1 => (h u hu0 hu1).2⟩

end

end LHA.General
