module

public import LHA.General.InvariantCuts
public import Mathlib.Data.Finset.Sort

/-!
# Finite subdivision into exactly guarded open pieces

Every constant-rate segment satisfying an unrestricted linear invariant
admits a finite subdivision. The original invariant holds at every boundary,
and each open subsegment satisfies one convex disjunct. Its validity is
checked by the affine endpoint guard proved in OpenSegmentGuards.
-/

@[expose] public section

namespace LHA.General

open LHA.Core

noncomputable section

theorem advanceByChange_reindex (v z : LHValuation Var) (l h u : ℝ) :
    advanceByChange (advanceByChange v z l) (fun x => (h - l) * z x) u =
      advanceByChange v z (l + u * (h - l)) := by
  funext x
  simp only [advanceByChange]
  ring

theorem boundary_and_open_piece_imply_invariant [Fintype Var]
    {p q : LinearConstraint Var} (hq : q ∈ linearDNF true p)
    (v z : LHValuation Var)
    (h0 : p.eval v) (h1 : p.eval (advanceByChange v z 1))
    (hg : (openEndpointGuard q).eval (endpointValuation v z)) :
    InvariantAlongChange p v z := by
  have hpoly := linearDNF_polyhedral p true q hq
  have hopen := (openEndpointGuard_exact hpoly v z).mp hg
  intro u hu0 hu1
  by_cases hzero : u = 0
  · have heq : advanceByChange v z u = v := by
      funext x
      simp [advanceByChange, hzero]
    rwa [heq]
  · by_cases hone : u = 1
    · simpa only [hone] using h1
    · have hu0' : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hzero)
      have hu1' : u < 1 := lt_of_le_of_ne hu1 hone
      exact (linearDNF_eval p (advanceByChange v z u) true).mp
        ⟨q, hq, hopen u hu0' hu1'⟩

def partitionCuts [Fintype Var]
    (p : LinearConstraint Var) (v z : LHValuation Var) : Finset ℝ := by
  classical
  exact insert 0 (insert 1 ((invariantCuts p v z).filter
    (fun u => 0 ≤ u ∧ u ≤ 1)))

theorem partitionCuts_contains_endpoints [Fintype Var]
    (p : LinearConstraint Var) (v z : LHValuation Var) :
    0 ∈ partitionCuts p v z ∧ 1 ∈ partitionCuts p v z := by
  classical
  simp [partitionCuts]

theorem partitionCuts_subset_unit [Fintype Var]
    (p : LinearConstraint Var) (v z : LHValuation Var) :
    ∀ u ∈ partitionCuts p v z, 0 ≤ u ∧ u ≤ 1 := by
  classical
  intro u hu
  simp only [partitionCuts, Finset.mem_insert, Finset.mem_filter] at hu
  rcases hu with rfl | rfl | ⟨_, hu⟩
  · norm_num
  · norm_num
  · exact hu

theorem finite_unit_partition (C : Finset ℝ)
    (h0 : 0 ∈ C) (h1 : 1 ∈ C)
    (hunit : ∀ u ∈ C, 0 ≤ u ∧ u ≤ 1) :
    ∃ n : ℕ, 0 < n ∧ ∃ ts : Fin (n + 1) → ℝ,
      StrictMono ts ∧ ts 0 = 0 ∧ ts (Fin.last n) = 1 ∧
        (∀ i, ts i ∈ C) ∧
        (∀ i : Fin n, ∀ u ∈ Set.Ioo (ts i.castSucc) (ts i.succ), u ∉ C) := by
  classical
  have hcard : 2 ≤ C.card := by
    have hs : ({0, 1} : Finset ℝ) ⊆ C := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact h0
      · exact h1
    have hc := Finset.card_le_card hs
    norm_num at hc
    exact hc
  let n := C.card - 1
  have hcard' : C.card = n + 1 := by dsimp [n]; omega
  let emb := C.orderEmbOfFin hcard'
  have hmono : StrictMono emb := emb.strictMono
  have hmem : ∀ i, emb i ∈ C := fun i => C.orderEmbOfFin_mem hcard' i
  have honto : ∀ u ∈ C, ∃ i, emb i = u := by
    intro u hu
    let i := (C.orderIsoOfFin hcard').symm ⟨u, hu⟩
    refine ⟨i, ?_⟩
    change ((C.orderIsoOfFin hcard') i : ℝ) = u
    simp [i]
  have hfirst : emb 0 = 0 := by
    obtain ⟨i, hi⟩ := honto 0 h0
    have hle : emb 0 ≤ emb i := hmono.monotone (Fin.zero_le i)
    have hge := (hunit (emb 0) (hmem 0)).1
    linarith
  have hlast : emb (Fin.last n) = 1 := by
    obtain ⟨i, hi⟩ := honto 1 h1
    have hge : emb i ≤ emb (Fin.last n) := hmono.monotone (Fin.le_last i)
    have hle := (hunit (emb (Fin.last n)) (hmem _)).2
    linarith
  refine ⟨n, by dsimp [n]; omega, emb, hmono, hfirst, hlast, hmem, ?_⟩
  intro i u hu huc
  obtain ⟨j, hj⟩ := honto u huc
  have hij : i.castSucc < j := emb.lt_iff_lt.mp (by simpa [hj] using hu.1)
  have hji : j < i.succ := emb.lt_iff_lt.mp (by simpa [hj] using hu.2)
  have hv1 : i.val < j.val := hij
  have hv2 : j.val < i.val + 1 := hji
  omega

theorem guarded_piece_on_cut_free_interval [Fintype Var]
    (p : LinearConstraint Var) (v z : LHValuation Var)
    (hi : InvariantAlongChange p v z) {l h : ℝ}
    (hl : 0 ≤ l) (hh : h ≤ 1) (hlh : l < h)
    (hcuts : ∀ u ∈ Set.Ioo l h, u ∉ invariantCuts p v z) :
    ∃ q ∈ linearDNF true p, PolyhedralConstraint q ∧
      p.eval (advanceByChange v z l) ∧
      p.eval (advanceByChange v z h) ∧
      (openEndpointGuard q).eval
        (endpointValuation (advanceByChange v z l)
          (fun x => (h - l) * z x)) := by
  obtain ⟨q, hq, hpoly, hopen⟩ :=
    convex_piece_on_cut_free_interval p v z hi hl hh hlh hcuts
  refine ⟨q, hq, hpoly, hi l hl (by linarith),
    hi h (by linarith) hh, ?_⟩
  apply (openEndpointGuard_exact hpoly _ _).mpr
  intro u hu0 hu1
  rw [advanceByChange_reindex]
  apply hopen
  have hr : 0 < h - l := sub_pos.mpr hlh
  constructor
  · nlinarith [mul_pos hu0 hr]
  · nlinarith [mul_pos (sub_pos.mpr hu1) hr]

theorem unrestricted_segment_finite_guarded_subdivision [Fintype Var]
    (p : LinearConstraint Var) (v z : LHValuation Var)
    (hi : InvariantAlongChange p v z) :
    ∃ n : ℕ, 0 < n ∧ ∃ ts : Fin (n + 1) → ℝ,
      StrictMono ts ∧ ts 0 = 0 ∧ ts (Fin.last n) = 1 ∧
        ∀ i : Fin n, ∃ q ∈ linearDNF true p, PolyhedralConstraint q ∧
          p.eval (advanceByChange v z (ts i.castSucc)) ∧
          p.eval (advanceByChange v z (ts i.succ)) ∧
          (openEndpointGuard q).eval
            (endpointValuation (advanceByChange v z (ts i.castSucc))
              (fun x => (ts i.succ - ts i.castSucc) * z x)) := by
  classical
  obtain ⟨n, hn, ts, hmono, h0, h1, hmem, hgap⟩ :=
    finite_unit_partition (partitionCuts p v z)
      (partitionCuts_contains_endpoints p v z).1
      (partitionCuts_contains_endpoints p v z).2
      (partitionCuts_subset_unit p v z)
  refine ⟨n, hn, ts, hmono, h0, h1, ?_⟩
  intro i
  have hl := (partitionCuts_subset_unit p v z _ (hmem i.castSucc)).1
  have hh := (partitionCuts_subset_unit p v z _ (hmem i.succ)).2
  have hlt : ts i.castSucc < ts i.succ := hmono (by simp)
  apply guarded_piece_on_cut_free_interval p v z hi hl hh hlt
  intro u hu hcut
  have h0u : 0 ≤ u := by linarith [hu.1]
  have h1u : u ≤ 1 := by linarith [hu.2]
  apply hgap i u hu
  simp [partitionCuts, hcut, h0u, h1u]

end

end LHA.General
