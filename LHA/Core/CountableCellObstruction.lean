module

public import Common.Queue
public import Lean.Elab.Tactic.Omega
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.MetricSpace.Pseudo.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Countable affine-cell obstruction

Equalities determine a vector subspace of the finite-dimensional witness
space. Strict inequalities select an open subset of that subspace.
-/

@[expose] public section

namespace LHA.Core

noncomputable section

open Filter

/-- A cell of a finite system of affine constraints.  Its free witnesses lie
in an open subset of the tangent space cut out by the active equalities. -/
structure ConstraintRunCell (m d : ℕ) where
  witnessDimension : ℕ
  tangent : Submodule ℝ (Fin witnessDimension → ℝ)
  domain : Set tangent
  domainOpen : IsOpen domain
  domainNonempty : domain.Nonempty
  inputLinear : tangent →ₗ[ℝ] (Fin m → ℝ)
  inputOffset : Fin m → ℝ
  configLinear : tangent →ₗ[ℝ] (Fin d → ℝ)
  configOffset : Fin d → ℝ

def ConstraintRunCell.input {m d : ℕ} (C : ConstraintRunCell m d)
    (z : C.tangent) : Fin m → ℝ :=
  fun i => C.inputLinear z i + C.inputOffset i

def ConstraintRunCell.config {m d : ℕ} (C : ConstraintRunCell m d)
    (z : C.tangent) : Fin d → ℝ :=
  fun i => C.configLinear z i + C.configOffset i

theorem exists_nonzero_line_mem_subspace_open {r : ℕ}
    (K : Submodule ℝ (Fin r → ℝ))
    {U : Set K} (hU : IsOpen U) {z : K} (hz : z ∈ U) (v : K) :
    ∃ t : ℝ, t ≠ 0 ∧ z + t • v ∈ U := by
  let line : ℝ → K := fun t => z + t • v
  have hline : Continuous line :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hnear : {t | line t ∈ U} ∈ nhds 0 := by
    have hznhds : U ∈ nhds z := hU.mem_nhds hz
    have hzero : line 0 = z := by simp [line]
    rw [← hzero] at hznhds
    exact hline.continuousAt hznhds
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨ε / 2, by linarith, ?_⟩
  apply hball
  rw [Metric.mem_ball]
  simp only [Real.dist_eq, sub_zero]
  rw [abs_of_pos (by linarith : 0 < ε / 2)]
  exact half_lt_self hε

theorem constraintCell_ker_le {m d : ℕ} (C : ConstraintRunCell m d)
    (hunique : ∀ ⦃z w⦄, z ∈ C.domain → w ∈ C.domain →
      C.config z = C.config w → C.input z = C.input w) :
    LinearMap.ker C.configLinear ≤ LinearMap.ker C.inputLinear := by
  intro v hv
  obtain ⟨z, hz⟩ := C.domainNonempty
  obtain ⟨t, htzero, hzt⟩ :=
    exists_nonzero_line_mem_subspace_open C.tangent C.domainOpen hz v
  have hconfigV : C.configLinear v = 0 := LinearMap.mem_ker.mp hv
  have hconfigEq : C.config z = C.config (z + t • v) := by
    funext i
    simp [ConstraintRunCell.config, hconfigV]
  have hinputEq := hunique hz hzt hconfigEq
  apply LinearMap.mem_ker.mpr
  funext i
  have hi := congrFun hinputEq i
  simp [ConstraintRunCell.input] at hi
  exact hi.resolve_left htzero

theorem constraintCell_input_rank_le_config_rank {m d : ℕ}
    (C : ConstraintRunCell m d)
    (hunique : ∀ ⦃z w⦄, z ∈ C.domain → w ∈ C.domain →
      C.config z = C.config w → C.input z = C.input w) :
    Module.finrank ℝ (LinearMap.range C.inputLinear) ≤
      Module.finrank ℝ (LinearMap.range C.configLinear) := by
  have hconfig := C.configLinear.finrank_range_add_finrank_ker
  have hinput := C.inputLinear.finrank_range_add_finrank_ker
  have hk : Module.finrank ℝ (LinearMap.ker C.configLinear) ≤
      Module.finrank ℝ (LinearMap.ker C.inputLinear) :=
    Submodule.finrank_mono (constraintCell_ker_le C hunique)
  omega

theorem constraintCell_input_rank_le {m d : ℕ}
    (C : ConstraintRunCell m d)
    (hunique : ∀ ⦃z w⦄, z ∈ C.domain → w ∈ C.domain →
      C.config z = C.config w → C.input z = C.input w) :
    Module.finrank ℝ (LinearMap.range C.inputLinear) ≤ d := by
  have hrank := constraintCell_input_rank_le_config_rank C hunique
  exact hrank.trans (by simpa using (LinearMap.range C.configLinear).finrank_le)

/-- Every real linear functional on a finite Cartesian power is continuous.
This elementary coordinate proof avoids importing the general
finite-dimensional topological theory. -/
theorem finLinear_continuous {m : ℕ}
    (f : (Fin m → ℝ) →ₗ[ℝ] ℝ) : Continuous f := by
  let e : Fin m → (Fin m → ℝ) := fun i => Pi.single i 1
  have hexpand : ∀ x : Fin m → ℝ, x = ∑ i, x i • e i := by
    intro x
    funext j
    simp [e, Pi.single_apply]
  have hformula : (fun x => f x) = fun x => ∑ i, x i * f (e i) := by
    funext x
    calc
      f x = f (∑ i, x i • e i) := congrArg f (hexpand x)
      _ = ∑ i, f (x i • e i) := by simp only [map_sum]
      _ = ∑ i, x i * f (e i) := by simp
  change Continuous (fun x => f x)
  rw [hformula]
  fun_prop

theorem proper_subspace_closed_hyperplane {m : ℕ}
    (p : Submodule ℝ (Fin m → ℝ)) (hp : p ≠ ⊤) :
    ∃ φ : (Fin m → ℝ) →ₗ[ℝ] ℝ,
      φ ≠ 0 ∧ p ≤ LinearMap.ker φ ∧ IsClosed (LinearMap.ker φ : Set (Fin m → ℝ)) := by
  obtain ⟨q, hpq⟩ := Submodule.exists_isCompl p
  have hq : q ≠ ⊥ := by
    intro hqbot
    apply hp
    have htop := hpq.sup_eq_top
    simpa [hqbot] using htop
  obtain ⟨y, hyq, hyzero⟩ := q.ne_bot_iff.mp hq
  have hcoord : ∃ i, y i ≠ 0 := by
    by_contra h
    push Not at h
    exact hyzero (funext h)
  obtain ⟨i, hi⟩ := hcoord
  let φ : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj i).comp (q.projection p hpq.symm)
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro hzero
    have hy := congrArg (fun g : (Fin m → ℝ) →ₗ[ℝ] ℝ => g y) hzero
    simp [φ, q.projection_apply_of_mem_left hpq.symm hyq] at hy
    exact hi hy
  · intro x hx
    apply LinearMap.mem_ker.mpr
    simp [φ, q.projection_apply_of_mem_right hpq.symm hx]
  · exact isClosed_eq (finLinear_continuous φ) continuous_const

theorem affine_range_in_closed_hyperplane {m : ℕ} {K : Type*}
    [AddCommGroup K] [Module ℝ K]
    (f : K →ₗ[ℝ] (Fin m → ℝ)) (offset : Fin m → ℝ)
    (hrank : Module.finrank ℝ (LinearMap.range f) < m) :
    ∃ H : Set (Fin m → ℝ),
      IsClosed H ∧ Set.range (fun z => f z + offset) ⊆ H ∧
        interior H = ∅ := by
  have hproper : LinearMap.range f ≠ ⊤ := by
    intro htop
    have : Module.finrank ℝ (LinearMap.range f) = m :=
      calc
        Module.finrank ℝ (LinearMap.range f) =
            Module.finrank ℝ (⊤ : Submodule ℝ (Fin m → ℝ)) :=
          congrArg (fun s : Submodule ℝ (Fin m → ℝ) => Module.finrank ℝ s) htop
        _ = Module.finrank ℝ (Fin m → ℝ) := finrank_top ℝ (Fin m → ℝ)
        _ = m := Module.finrank_fin_fun ℝ
    omega
  obtain ⟨φ, hφzero, hrange, hclosedKer⟩ :=
    proper_subspace_closed_hyperplane (LinearMap.range f) hproper
  let H : Set (Fin m → ℝ) := {x | φ x = φ offset}
  refine ⟨H, ?_, ?_, ?_⟩
  · exact isClosed_eq (finLinear_continuous φ) continuous_const
  · rintro x ⟨z, rfl⟩
    have hz : f z ∈ LinearMap.ker φ := hrange (LinearMap.mem_range_self f z)
    change φ (f z + offset) = φ offset
    rw [map_add, LinearMap.mem_ker.mp hz, zero_add]
  · by_contra hne
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hxH : x ∈ H := interior_subset hx
    have hφexists : ∃ v, φ v ≠ 0 := by
      by_contra h
      push Not at h
      exact hφzero (LinearMap.ext h)
    obtain ⟨v, hv⟩ := hφexists
    have hopen := isOpen_interior.mem_nhds hx
    have hline : Continuous (fun t : ℝ => x + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hnear : {t : ℝ | x + t • v ∈ interior H} ∈ nhds 0 := by
      have hzero : x + (0 : ℝ) • v = x := by simp
      rw [← hzero] at hopen
      change (fun t : ℝ => x + t • v) ⁻¹' interior H ∈ nhds 0
      exact hline.continuousAt hopen
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnear
    have ht : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball]
      simp only [Real.dist_eq, sub_zero]
      rw [abs_of_pos (by linarith : 0 < ε / 2)]
      linarith
    have hmemH : x + (ε / 2) • v ∈ H := interior_subset (hball ht)
    change φ x = φ offset at hxH
    change φ (x + (ε / 2) • v) = φ offset at hmemH
    rw [map_add, map_smul, hxH] at hmemH
    have hεtwo : ε / 2 ≠ 0 := by linarith
    have hsmul : (ε / 2) • φ v = 0 := by linarith
    exact hv (smul_eq_zero.mp hsmul |>.resolve_left hεtwo)

/-- Countably many affine-constraint cells whose configurations determine
their visible parameters cannot cover an open parameter region of larger
dimension than the configuration space. -/
theorem no_countable_constraintCell_cover {I : Type*} [Countable I]
    {m d : ℕ} (hdm : d < m)
    {U : Set (Fin m → ℝ)} (hU : IsOpen U) (hUne : U.Nonempty)
    (cell : I → ConstraintRunCell m d)
    (hunique : ∀ k, ∀ ⦃z w⦄,
      z ∈ (cell k).domain → w ∈ (cell k).domain →
      (cell k).config z = (cell k).config w →
        (cell k).input z = (cell k).input w)
    (hcover : ∀ p ∈ U, ∃ k z,
      z ∈ (cell k).domain ∧ (cell k).input z = p) : False := by
  have hhyper : ∀ k, ∃ H : Set (Fin m → ℝ),
      IsClosed H ∧
      Set.range (fun z => (cell k).input z) ⊆ H ∧
      interior H = ∅ := by
    intro k
    have hrank := constraintCell_input_rank_le (cell k) (hunique k)
    have hlt : Module.finrank ℝ (LinearMap.range (cell k).inputLinear) < m :=
      hrank.trans_lt hdm
    convert affine_range_in_closed_hyperplane
      (cell k).inputLinear (cell k).inputOffset hlt using 1
    ext z i
    rfl
  choose H hHclosed hHrange hHint using hhyper
  let piece : I → Set U := fun k => {p | p.1 ∈ H k}
  have hpieceClosed : ∀ k, IsClosed (piece k) := by
    intro k
    exact (hHclosed k).preimage continuous_subtype_val
  have hpieceCover : ⋃ k, piece k = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    obtain ⟨k, z, hz, hzp⟩ := hcover p.1 p.2
    apply Set.mem_iUnion.mpr
    refine ⟨k, ?_⟩
    change p.1 ∈ H k
    rw [← hzp]
    exact hHrange k ⟨z, rfl⟩
  obtain ⟨u, hu⟩ := hUne
  letI : Nonempty U := ⟨⟨u, hu⟩⟩
  letI : BaireSpace U := hU.baireSpace
  obtain ⟨k, hk⟩ :=
    nonempty_interior_of_iUnion_of_closed hpieceClosed hpieceCover
  let Vsub : Set U := interior (piece k)
  let V : Set (Fin m → ℝ) := (Vsub : Set (Fin m → ℝ))
  have hVopen : IsOpen V := by
    exact isOpen_interior.trans hU
  have hVnonempty : V.Nonempty := by
    obtain ⟨p, hp⟩ := hk
    exact ⟨p.1, ⟨p, hp, rfl⟩⟩
  have hVsubH : V ⊆ H k := by
    rintro x ⟨p, hp, rfl⟩
    have hpPiece : p ∈ piece k := interior_subset hp
    exact hpPiece
  obtain ⟨x, hxV⟩ := hVnonempty
  have hxInterior : x ∈ interior (H k) :=
    interior_maximal hVsubH hVopen hxV
  rw [hHint k] at hxInterior
  exact hxInterior

end

end LHA.Core
