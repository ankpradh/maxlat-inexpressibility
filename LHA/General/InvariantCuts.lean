module

public import LHA.General.OpenSegmentGuards
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Finite cuts of a segment with an unrestricted linear invariant

A nonconstant linear test has at most one zero along a constant-rate
trajectory. Between the finitely many zeros, its truth value is constant.
The same holds for every Boolean combination of the tests. On each such
open interval, one convex disjunct of the invariant holds throughout.
-/

@[expose] public section

namespace LHA.General

open LHA.Core

noncomputable section

def constraintTests : LinearConstraint Var → List (LinearExpression Var × ℝ)
  | .truth => []
  | .lt e c => [(e, c)]
  | .eq e c => [(e, c)]
  | .gt e c => [(e, c)]
  | .not p => constraintTests p
  | .and p q => constraintTests p ++ constraintTests q
  | .or p q => constraintTests p ++ constraintTests q

def atomCuts [Fintype Var]
    (v z : LHValuation Var) (t : LinearExpression Var × ℝ) : Finset ℝ := by
  classical
  exact if t.1.eval z = 0 then ∅ else {(t.2 - t.1.eval v) / t.1.eval z}

def testCuts [Fintype Var]
    (v z : LHValuation Var) (tests : List (LinearExpression Var × ℝ)) :
    Finset ℝ := by
  classical
  exact tests.toFinset.biUnion (atomCuts v z)

def invariantTests (p : LinearConstraint Var) :
    List (LinearExpression Var × ℝ) :=
  (linearDNF true p).flatMap constraintTests

def invariantCuts [Fintype Var]
    (p : LinearConstraint Var) (v z : LHValuation Var) : Finset ℝ :=
  testCuts v z (invariantTests p)

theorem atom_zero_mem_cuts [Fintype Var]
    (v z : LHValuation Var) (e : LinearExpression Var) (c u : ℝ)
    (hr : e.eval z ≠ 0)
    (hz : e.eval (advanceByChange v z u) = c) :
    u ∈ atomCuts v z (e, c) := by
  classical
  have heq : u = (c - e.eval v) / e.eval z := by
    apply (eq_div_iff hr).mpr
    rw [LinearExpression.eval_change] at hz
    linarith
  simp [atomCuts, hr, heq]

theorem atomCuts_subset_testCuts [Fintype Var]
    (v z : LHValuation Var) (tests : List (LinearExpression Var × ℝ))
    {t : LinearExpression Var × ℝ} (ht : t ∈ tests) :
    atomCuts v z t ⊆ testCuts v z tests := by
  classical
  intro u hu
  exact Finset.mem_biUnion.mpr ⟨t, List.mem_toFinset.mpr ht, hu⟩

theorem negative_constant_on_zero_free_interval
    {f : ℝ → ℝ} (hf : Continuous f) {l h s t : ℝ}
    (hs : s ∈ Set.Ioo l h) (ht : t ∈ Set.Ioo l h)
    (hn : ∀ u ∈ Set.Ioo l h, f u ≠ 0) :
    f s < 0 ↔ f t < 0 := by
  have transfer {a b : ℝ} (ha : a ∈ Set.Ioo l h)
      (hb : b ∈ Set.Ioo l h) (hneg : f a < 0) : f b < 0 := by
    by_contra hnot
    have hnonneg : 0 ≤ f b := le_of_not_gt hnot
    rcases le_total a b with hab | hba
    · obtain ⟨u, hu, hfu⟩ :=
        intermediate_value_Icc hab hf.continuousOn ⟨hneg.le, hnonneg⟩
      exact hn u ⟨lt_of_lt_of_le ha.1 hu.1,
        lt_of_le_of_lt hu.2 hb.2⟩ hfu
    · obtain ⟨u, hu, hfu⟩ :=
        intermediate_value_Icc' hba hf.continuousOn ⟨hneg.le, hnonneg⟩
      exact hn u ⟨lt_of_lt_of_le hb.1 hu.1,
        lt_of_le_of_lt hu.2 ha.2⟩ hfu
  exact ⟨transfer hs ht, transfer ht hs⟩

def SameTestTruth [Fintype Var]
    (v z : LHValuation Var) (s t : ℝ)
    (test : LinearExpression Var × ℝ) : Prop :=
  let fs := test.1.eval (advanceByChange v z s)
  let ft := test.1.eval (advanceByChange v z t)
  (fs < test.2 ↔ ft < test.2) ∧
  (fs = test.2 ↔ ft = test.2) ∧
  (test.2 < fs ↔ test.2 < ft)

theorem atom_truth_constant_between_cuts [Fintype Var]
    (v z : LHValuation Var) (tests : List (LinearExpression Var × ℝ))
    {test : LinearExpression Var × ℝ} (htest : test ∈ tests)
    {l h s t : ℝ} (hs : s ∈ Set.Ioo l h) (ht : t ∈ Set.Ioo l h)
    (hcuts : ∀ u ∈ Set.Ioo l h, u ∉ testCuts v z tests) :
    SameTestTruth v z s t test := by
  rcases test with ⟨e, c⟩
  by_cases hr : e.eval z = 0
  · simp [SameTestTruth, LinearExpression.eval_change, hr]
  · let f : ℝ → ℝ := fun u => e.eval v + u * e.eval z - c
    have hf : Continuous f :=
      (continuous_const.add (continuous_id.mul continuous_const)).sub continuous_const
    have hn : ∀ u ∈ Set.Ioo l h, f u ≠ 0 := by
      intro u hu hz
      have heq : e.eval (advanceByChange v z u) = c := by
        rw [LinearExpression.eval_change]
        dsimp [f] at hz
        linarith
      exact hcuts u hu (atomCuts_subset_testCuts v z tests htest
        (atom_zero_mem_cuts v z e c u hr heq))
    have hlt := negative_constant_on_zero_free_interval hf hs ht hn
    have hgt := negative_constant_on_zero_free_interval hf.neg hs ht
      (fun u hu => neg_ne_zero.mpr (hn u hu))
    have hsne := hn s hs
    have htne := hn t ht
    dsimp [SameTestTruth]
    simp only [LinearExpression.eval_change]
    refine ⟨?_, ?_, ?_⟩
    · simpa [f] using hlt
    · have hsn : e.eval v + s * e.eval z ≠ c := by
        intro heq
        exact hsne (by dsimp [f]; linarith)
      have htn : e.eval v + t * e.eval z ≠ c := by
        intro heq
        exact htne (by dsimp [f]; linarith)
      simp [hsn, htn]
    · simpa [f] using hgt

theorem constraint_eval_of_same_tests [Fintype Var]
    (p : LinearConstraint Var) (v z : LHValuation Var) (s t : ℝ)
    (ht : ∀ test ∈ constraintTests p, SameTestTruth v z s t test) :
    p.eval (advanceByChange v z s) ↔ p.eval (advanceByChange v z t) := by
  induction p with
  | truth => rfl
  | lt e c => exact (ht (e, c) (by simp [constraintTests])).1
  | eq e c => exact (ht (e, c) (by simp [constraintTests])).2.1
  | gt e c => exact (ht (e, c) (by simp [constraintTests])).2.2
  | not p ih => exact not_congr (ih ht)
  | and p q ihp ihq =>
      exact and_congr (ihp (fun test htest => ht test (by simp [constraintTests, htest])))
        (ihq (fun test htest => ht test (by simp [constraintTests, htest])))
  | or p q ihp ihq =>
      exact or_congr (ihp (fun test htest => ht test (by simp [constraintTests, htest])))
        (ihq (fun test htest => ht test (by simp [constraintTests, htest])))

theorem convex_piece_on_cut_free_interval [Fintype Var]
    (p : LinearConstraint Var) (v z : LHValuation Var)
    (hi : InvariantAlongChange p v z) {l h : ℝ}
    (hl : 0 ≤ l) (hh : h ≤ 1) (hlh : l < h)
    (hcuts : ∀ u ∈ Set.Ioo l h, u ∉ invariantCuts p v z) :
    ∃ q ∈ linearDNF true p,
      PolyhedralConstraint q ∧
        ∀ u ∈ Set.Ioo l h, q.eval (advanceByChange v z u) := by
  let mid := (l + h) / 2
  have hmid : mid ∈ Set.Ioo l h := by dsimp [mid]; constructor <;> linarith
  have hp := hi mid (by linarith [hmid.1]) (by linarith [hmid.2])
  obtain ⟨q, hq, hqmid⟩ := (linearDNF_eval p (advanceByChange v z mid) true).mpr hp
  refine ⟨q, hq, linearDNF_polyhedral p true q hq, ?_⟩
  intro u hu
  apply (constraint_eval_of_same_tests q v z mid u ?_).mp hqmid
  intro test htest
  have hmem : test ∈ invariantTests p :=
    List.mem_flatMap.mpr ⟨q, hq, htest⟩
  exact atom_truth_constant_between_cuts v z (invariantTests p) hmem hmid hu hcuts

end

end LHA.General
