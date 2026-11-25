module

public import LHA.Core.CountableCellObstruction

/-!
# Cells of finite affine comparison systems

A finite collection of affine expressions partitions a witness space according
to whether each expression is negative, zero, or positive.  On every nonempty
part, the zero expressions determine a tangent subspace and the remaining
strict comparisons determine an open subset of that subspace.
-/

@[expose] public section

namespace LHA.Core

noncomputable section

inductive AffineSign where
  | negative
  | zero
  | positive
  deriving DecidableEq

def AffineSign.code : AffineSign → Fin 3
  | .negative => 0
  | .zero => 1
  | .positive => 2

theorem AffineSign.code_injective : Function.Injective AffineSign.code := by
  intro s t h
  cases s <;> cases t <;> simp [AffineSign.code] at h ⊢

instance : Finite AffineSign :=
  Finite.of_injective AffineSign.code AffineSign.code_injective

structure RealAffineForm (n : ℕ) where
  linear : (Fin n → ℝ) →ₗ[ℝ] ℝ
  offset : ℝ

def RealAffineForm.eval {n : ℕ} (f : RealAffineForm n)
    (x : Fin n → ℝ) : ℝ := f.linear x + f.offset

def HasAffineSign {n : ℕ} (f : RealAffineForm n)
    (s : AffineSign) (x : Fin n → ℝ) : Prop :=
  match s with
  | .negative => f.eval x < 0
  | .zero => f.eval x = 0
  | .positive => 0 < f.eval x

def StrictAffineSign {n : ℕ} (f : RealAffineForm n)
    (s : AffineSign) (x : Fin n → ℝ) : Prop :=
  match s with
  | .negative => f.eval x < 0
  | .zero => True
  | .positive => 0 < f.eval x

def affineSignOf (r : ℝ) : AffineSign :=
  if r < 0 then .negative else if r = 0 then .zero else .positive

theorem hasAffineSign_signOf {n : ℕ} (f : RealAffineForm n)
    (x : Fin n → ℝ) : HasAffineSign f (affineSignOf (f.eval x)) x := by
  by_cases hneg : f.eval x < 0
  · simp [affineSignOf, hneg, HasAffineSign]
  · by_cases hzero : f.eval x = 0
    · simp [affineSignOf, hneg, hzero, HasAffineSign]
    · have hpos : 0 < f.eval x :=
        lt_of_le_of_ne (le_of_not_gt hneg) (Ne.symm hzero)
      simp [affineSignOf, hneg, hzero, HasAffineSign, hpos]

theorem hasAffineSign_unique {n : ℕ} {f : RealAffineForm n}
    {s t : AffineSign} {x : Fin n → ℝ}
    (hs : HasAffineSign f s x) (ht : HasAffineSign f t x) : s = t := by
  cases s <;> cases t <;> simp [HasAffineSign] at hs ht ⊢ <;> linarith

def SameAffineSigns {n a : ℕ} (atom : Fin a → RealAffineForm n)
    (x y : Fin n → ℝ) : Prop :=
  ∀ i s, HasAffineSign (atom i) s x ↔ HasAffineSign (atom i) s y

def SignInvariant {n a : ℕ} (atom : Fin a → RealAffineForm n)
    (P : (Fin n → ℝ) → Prop) : Prop :=
  ∀ ⦃x y⦄, SameAffineSigns atom x y → (P x ↔ P y)

structure RealAffineMap (n m : ℕ) where
  linear : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)
  offset : Fin m → ℝ

def RealAffineMap.apply {n m : ℕ} (f : RealAffineMap n m)
    (x : Fin n → ℝ) : Fin m → ℝ := f.linear x + f.offset

def signTangent {n a : ℕ} (atom : Fin a → RealAffineForm n)
    (σ : Fin a → AffineSign) : Submodule ℝ (Fin n → ℝ) :=
  ⨅ i, if σ i = .zero then LinearMap.ker (atom i).linear else ⊤

def SignPatternRealized {n a : ℕ} (atom : Fin a → RealAffineForm n)
    (P : (Fin n → ℝ) → Prop) (σ : Fin a → AffineSign) : Prop :=
  ∃ x, P x ∧ ∀ i, HasAffineSign (atom i) (σ i) x

abbrev RealizedSignPattern {n a : ℕ} (atom : Fin a → RealAffineForm n)
    (P : (Fin n → ℝ) → Prop) :=
  {σ : Fin a → AffineSign // SignPatternRealized atom P σ}

def signPatternBase {n a : ℕ} {atom : Fin a → RealAffineForm n}
    {P : (Fin n → ℝ) → Prop} (σ : RealizedSignPattern atom P) :
    Fin n → ℝ := σ.property.choose

theorem signPatternBase_valid {n a : ℕ}
    {atom : Fin a → RealAffineForm n} {P : (Fin n → ℝ) → Prop}
    (σ : RealizedSignPattern atom P) : P (signPatternBase σ) :=
  σ.property.choose_spec.1

theorem signPatternBase_sign {n a : ℕ}
    {atom : Fin a → RealAffineForm n} {P : (Fin n → ℝ) → Prop}
    (σ : RealizedSignPattern atom P) (i : Fin a) :
    HasAffineSign (atom i) (σ.1 i) (signPatternBase σ) :=
  σ.property.choose_spec.2 i

def signCellDomain {n a : ℕ} {atom : Fin a → RealAffineForm n}
    {P : (Fin n → ℝ) → Prop} (σ : RealizedSignPattern atom P) :
    Set (signTangent atom σ.1) :=
  {v | ∀ i, StrictAffineSign (atom i) (σ.1 i)
    (signPatternBase σ + v.1)}

theorem signCellDomain_open {n a : ℕ}
    {atom : Fin a → RealAffineForm n} {P : (Fin n → ℝ) → Prop}
    (σ : RealizedSignPattern atom P) : IsOpen (signCellDomain σ) := by
  rw [show signCellDomain σ = ⋂ i,
      {v | StrictAffineSign (atom i) (σ.1 i)
        (signPatternBase σ + v.1)} by ext v; simp [signCellDomain]]
  apply isOpen_iInter_of_finite
  intro i
  have harg : Continuous (fun v : signTangent atom σ.1 =>
      signPatternBase σ + v.1) :=
    continuous_const.add continuous_subtype_val
  have heval : Continuous (fun v : signTangent atom σ.1 =>
      (atom i).eval (signPatternBase σ + v.1)) := by
    exact ((finLinear_continuous (atom i).linear).comp harg).add continuous_const
  cases hσ : σ.1 i with
  | negative =>
      exact isOpen_lt heval continuous_const
  | zero =>
      exact isOpen_univ
  | positive =>
      exact isOpen_lt continuous_const heval

theorem zero_mem_signCellDomain {n a : ℕ}
    {atom : Fin a → RealAffineForm n} {P : (Fin n → ℝ) → Prop}
    (σ : RealizedSignPattern atom P) :
    (0 : signTangent atom σ.1) ∈ signCellDomain σ := by
  intro i
  have hi := signPatternBase_sign σ i
  cases hσ : σ.1 i <;>
    simp [StrictAffineSign, HasAffineSign, hσ] at hi ⊢ <;>
    exact hi

abbrev signConstraintCell {n a m d : ℕ}
    {atom : Fin a → RealAffineForm n} {P : (Fin n → ℝ) → Prop}
    (input : RealAffineMap n m) (config : RealAffineMap n d)
    (σ : RealizedSignPattern atom P) : ConstraintRunCell m d where
  witnessDimension := n
  tangent := signTangent atom σ.1
  domain := signCellDomain σ
  domainOpen := signCellDomain_open σ
  domainNonempty := ⟨0, zero_mem_signCellDomain σ⟩
  inputLinear := input.linear.comp (signTangent atom σ.1).subtype
  inputOffset := input.apply (signPatternBase σ)
  configLinear := config.linear.comp (signTangent atom σ.1).subtype
  configOffset := config.apply (signPatternBase σ)

theorem signConstraintCell_input {n a m d : ℕ}
    {atom : Fin a → RealAffineForm n} {P : (Fin n → ℝ) → Prop}
    (input : RealAffineMap n m) (config : RealAffineMap n d)
    (σ : RealizedSignPattern atom P) (v : signTangent atom σ.1) :
    (signConstraintCell input config σ).input v =
      input.apply (signPatternBase σ + v.1) := by
  funext i
  change input.linear v.1 i +
      (input.linear (signPatternBase σ) + input.offset) i =
    (input.linear (signPatternBase σ + v.1) + input.offset) i
  rw [map_add]
  simp only [Pi.add_apply]
  abel_nf

theorem signConstraintCell_config {n a m d : ℕ}
    {atom : Fin a → RealAffineForm n} {P : (Fin n → ℝ) → Prop}
    (input : RealAffineMap n m) (config : RealAffineMap n d)
    (σ : RealizedSignPattern atom P) (v : signTangent atom σ.1) :
    (signConstraintCell input config σ).config v =
      config.apply (signPatternBase σ + v.1) := by
  funext i
  change config.linear v.1 i +
      (config.linear (signPatternBase σ) + config.offset) i =
    (config.linear (signPatternBase σ + v.1) + config.offset) i
  rw [map_add]
  simp only [Pi.add_apply]
  abel_nf

theorem signCell_has_base_signs {n a : ℕ}
    {atom : Fin a → RealAffineForm n} {P : (Fin n → ℝ) → Prop}
    (σ : RealizedSignPattern atom P)
    (v : signTangent atom σ.1) (hv : v ∈ signCellDomain σ) :
    ∀ i, HasAffineSign (atom i) (σ.1 i)
      (signPatternBase σ + v.1) := by
  intro i
  have hvStrict := hv i
  cases hσ : σ.1 i with
  | negative =>
      simpa [StrictAffineSign, HasAffineSign, hσ] using hvStrict
  | positive =>
      simpa [StrictAffineSign, HasAffineSign, hσ] using hvStrict
  | zero =>
      have hvker : v.1 ∈ LinearMap.ker (atom i).linear := by
        have hvTan := v.2
        change v.1 ∈ ⨅ j, if σ.1 j = .zero then
          LinearMap.ker (atom j).linear else ⊤ at hvTan
        rw [Submodule.mem_iInf] at hvTan
        simpa [hσ] using hvTan i
      have hbase := signPatternBase_sign σ i
      simp only [hσ, HasAffineSign, RealAffineForm.eval] at hbase
      change (atom i).eval (signPatternBase σ + v.1) = 0
      simp only [RealAffineForm.eval, map_add, LinearMap.mem_ker.mp hvker]
      linarith

theorem signCell_valid {n a : ℕ}
    {atom : Fin a → RealAffineForm n} {P : (Fin n → ℝ) → Prop}
    (hinvariant : SignInvariant atom P)
    (σ : RealizedSignPattern atom P)
    (v : signTangent atom σ.1) (hv : v ∈ signCellDomain σ) :
    P (signPatternBase σ + v.1) := by
  apply (hinvariant ?_).mp (signPatternBase_valid σ)
  intro i s
  have hb := signPatternBase_sign σ i
  have hvb := signCell_has_base_signs σ v hv i
  constructor
  · intro hs
    have heq := hasAffineSign_unique hs hb
    subst s
    exact hvb
  · intro hs
    have heq := hasAffineSign_unique hs hvb
    subst s
    exact hb

theorem difference_mem_signTangent {n a : ℕ}
    {atom : Fin a → RealAffineForm n} {P : (Fin n → ℝ) → Prop}
    (σ : RealizedSignPattern atom P) {x : Fin n → ℝ}
    (hx : ∀ i, HasAffineSign (atom i) (σ.1 i) x) :
    x - signPatternBase σ ∈ signTangent atom σ.1 := by
  rw [signTangent, Submodule.mem_iInf]
  intro i
  by_cases hi : σ.1 i = .zero
  · simp only [hi, ite_eq_left, LinearMap.mem_ker]
    have hxzero := hx i
    have hbzero := signPatternBase_sign σ i
    simp only [hi, HasAffineSign, RealAffineForm.eval] at hxzero hbzero
    rw [map_sub]
    linarith
  · simp [hi]

theorem difference_mem_signCellDomain {n a : ℕ}
    {atom : Fin a → RealAffineForm n} {P : (Fin n → ℝ) → Prop}
    (σ : RealizedSignPattern atom P) {x : Fin n → ℝ}
    (hx : ∀ i, HasAffineSign (atom i) (σ.1 i) x) :
    (⟨x - signPatternBase σ,
      difference_mem_signTangent σ hx⟩ : signTangent atom σ.1) ∈
        signCellDomain σ := by
  intro i
  have hxi := hx i
  cases hσ : σ.1 i <;>
    simp [StrictAffineSign, hσ, HasAffineSign] at hxi ⊢ <;>
    simpa using hxi

structure FiniteAffineRunRelation (m d : ℕ) where
  witnessDimension : ℕ
  atomCount : ℕ
  atom : Fin atomCount → RealAffineForm witnessDimension
  valid : (Fin witnessDimension → ℝ) → Prop
  valid_signInvariant : SignInvariant atom valid
  input : RealAffineMap witnessDimension m
  config : RealAffineMap witnessDimension d

def witnessSignPattern {n a : ℕ} (atom : Fin a → RealAffineForm n)
    (x : Fin n → ℝ) : Fin a → AffineSign :=
  fun i => affineSignOf ((atom i).eval x)

theorem witnessSignPattern_hasSign {n a : ℕ}
    (atom : Fin a → RealAffineForm n) (x : Fin n → ℝ) :
    ∀ i, HasAffineSign (atom i) (witnessSignPattern atom x i) x := by
  intro i
  exact hasAffineSign_signOf (atom i) x

abbrev AffineRunCellIndex {I : Type*} {m d : ℕ}
    (shape : I → FiniteAffineRunRelation m d) :=
  Σ i : I, RealizedSignPattern (shape i).atom (shape i).valid

/-- A countable family of finite affine comparison systems cannot carry an
injective continuation summary from an open `m`-parameter family into only
`d < m` real configuration coordinates. -/
theorem no_countable_finiteAffineRunRelation
    {I : Type*} [Countable I] {m d : ℕ} (hdm : d < m)
    {U : Set (Fin m → ℝ)} (hU : IsOpen U) (hUne : U.Nonempty)
    (shape : I → FiniteAffineRunRelation m d)
    (hunique : ∀ i ⦃x y⦄,
      (shape i).valid x → (shape i).valid y →
      (shape i).config.apply x = (shape i).config.apply y →
        (shape i).input.apply x = (shape i).input.apply y)
    (hcover : ∀ p ∈ U, ∃ i x,
      (shape i).valid x ∧ (shape i).input.apply x = p) : False := by
  apply no_countable_constraintCell_cover
    (I := AffineRunCellIndex shape) hdm hU hUne
    (fun idx => signConstraintCell
      (shape idx.1).input (shape idx.1).config idx.2)
  · rintro ⟨i, σ⟩ z w hz hw hconfig
    have hzValid : (shape i).valid (signPatternBase σ + z.1) :=
      signCell_valid (shape i).valid_signInvariant σ z hz
    have hwValid : (shape i).valid (signPatternBase σ + w.1) :=
      signCell_valid (shape i).valid_signInvariant σ w hw
    have hcfg : (shape i).config.apply
        (signPatternBase σ + z.1) =
        (shape i).config.apply (signPatternBase σ + w.1) := by
      simpa only [signConstraintCell_config] using hconfig
    have hin := hunique i hzValid hwValid hcfg
    simpa only [signConstraintCell_input] using hin
  · intro p hp
    obtain ⟨i, x, hxValid, hxInput⟩ := hcover p hp
    let σ : RealizedSignPattern (shape i).atom (shape i).valid :=
      ⟨witnessSignPattern (shape i).atom x,
        ⟨x, hxValid, witnessSignPattern_hasSign (shape i).atom x⟩⟩
    let v : signTangent (shape i).atom σ.1 :=
      ⟨x - signPatternBase σ,
        difference_mem_signTangent σ
          (witnessSignPattern_hasSign (shape i).atom x)⟩
    refine ⟨⟨i, σ⟩, v, ?_, ?_⟩
    · simpa [v] using
        (difference_mem_signCellDomain σ
          (witnessSignPattern_hasSign (shape i).atom x))
    · simp only [signConstraintCell_input]
      rw [show signPatternBase σ + (x - signPatternBase σ) = x by abel]
      exact hxInput

end

end LHA.Core
