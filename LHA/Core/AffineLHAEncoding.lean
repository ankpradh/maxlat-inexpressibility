module

public import LHA.Core.AffineFormulaCells
public import LHA.Core.LHAMaxLatencyRecognizer
public import Mathlib.Data.List.OfFn

/-!
# Affine encoding of invariant-free linear-hybrid runs

`InvariantFree` states that every location invariant of a linear hybrid
automaton is `truth`. For such an automaton and a fixed finite edge sequence,
durations and per-segment increments are sufficient witnesses for a run.
Rate bounds, guards, assignments, and visible timestamp equations are all
affine comparisons in those witnesses.
-/

@[expose] public section

namespace LHA.Core

noncomputable section

def InvariantFree [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId) : Prop :=
  ∀ q, A.invariant q = .truth

def RealAffineForm.const (n : ℕ) (c : ℝ) : RealAffineForm n :=
  ⟨0, c⟩

def RealAffineForm.add {n : ℕ} (f g : RealAffineForm n) : RealAffineForm n :=
  ⟨f.linear + g.linear, f.offset + g.offset⟩

def RealAffineForm.neg {n : ℕ} (f : RealAffineForm n) : RealAffineForm n :=
  ⟨-f.linear, -f.offset⟩

def RealAffineForm.sub {n : ℕ} (f g : RealAffineForm n) : RealAffineForm n :=
  f.add g.neg

def RealAffineForm.smul {n : ℕ} (c : ℝ) (f : RealAffineForm n) :
    RealAffineForm n :=
  ⟨c • f.linear, c * f.offset⟩

@[simp] theorem RealAffineForm.eval_const {n : ℕ} (c : ℝ) (z : Fin n → ℝ) :
    (RealAffineForm.const n c).eval z = c := by
  simp [RealAffineForm.const, RealAffineForm.eval]

@[simp] theorem RealAffineForm.eval_add {n : ℕ} (f g : RealAffineForm n)
    (z : Fin n → ℝ) : (f.add g).eval z = f.eval z + g.eval z := by
  simp [RealAffineForm.add, RealAffineForm.eval]
  ring

@[simp] theorem RealAffineForm.eval_neg {n : ℕ} (f : RealAffineForm n)
    (z : Fin n → ℝ) : f.neg.eval z = -f.eval z := by
  simp [RealAffineForm.neg, RealAffineForm.eval]
  ring

@[simp] theorem RealAffineForm.eval_sub {n : ℕ} (f g : RealAffineForm n)
    (z : Fin n → ℝ) : (f.sub g).eval z = f.eval z - g.eval z := by
  simp [RealAffineForm.sub]
  ring

@[simp] theorem RealAffineForm.eval_smul {n : ℕ} (c : ℝ)
    (f : RealAffineForm n) (z : Fin n → ℝ) :
    (f.smul c).eval z = c * f.eval z := by
  simp [RealAffineForm.smul, RealAffineForm.eval]
  ring

def affineFormsToMap {n k : ℕ} (f : Fin k → RealAffineForm n) :
    RealAffineMap n k where
  linear :=
    { toFun := fun z i => (f i).linear z
      map_add' := by intro x y; funext i; simp
      map_smul' := by intro c x; funext i; simp }
  offset := fun i => (f i).offset

@[simp] theorem affineFormsToMap_apply {n k : ℕ}
    (f : Fin k → RealAffineForm n) (z : Fin n → ℝ) :
    (affineFormsToMap f).apply z = fun i => (f i).eval z := by
  funext i
  rfl

def evalAffineValuation {n : ℕ} (v : Var → RealAffineForm n)
    (z : Fin n → ℝ) : LHValuation Var :=
  fun x => (v x).eval z

def affineLinearExpression [Fintype Var] {n : ℕ}
    (e : LinearExpression Var) (v : Var → RealAffineForm n) : RealAffineForm n :=
  ⟨Finset.univ.sum fun x => (e.coefficient x : ℝ) • (v x).linear,
    Finset.univ.sum fun x => (e.coefficient x : ℝ) * (v x).offset⟩

@[simp] theorem affineLinearExpression_eval [Fintype Var] {n : ℕ}
    (e : LinearExpression Var) (v : Var → RealAffineForm n)
    (z : Fin n → ℝ) :
    (affineLinearExpression e v).eval z = e.eval (evalAffineValuation v z) := by
  simp only [affineLinearExpression, RealAffineForm.eval, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, LinearExpression.eval, evalAffineValuation]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

def constraintAffineAtoms [Fintype Var] {n : ℕ}
    (v : Var → RealAffineForm n) : LinearConstraint Var → List (RealAffineForm n)
  | .truth => []
  | .lt e c => [(affineLinearExpression e v).sub (.const n c)]
  | .eq e c => [(affineLinearExpression e v).sub (.const n c)]
  | .gt e c => [(affineLinearExpression e v).sub (.const n c)]
  | .not p => constraintAffineAtoms v p
  | .and p q => constraintAffineAtoms v p ++ constraintAffineAtoms v q
  | .or p q => constraintAffineAtoms v p ++ constraintAffineAtoms v q

def SameSignsOnList {n : ℕ} (atoms : List (RealAffineForm n))
    (x y : Fin n → ℝ) : Prop :=
  ∀ f ∈ atoms, ∀ s, HasAffineSign f s x ↔ HasAffineSign f s y

theorem sameSignsOnList_mono {n : ℕ} {a b : List (RealAffineForm n)}
    {x y : Fin n → ℝ} (hab : a ⊆ b) (h : SameSignsOnList b x y) :
    SameSignsOnList a x y := by
  intro f hf
  exact h f (hab hf)

theorem sameSigns_preserves_lt_zero {n : ℕ} {f : RealAffineForm n}
    {x y : Fin n → ℝ} (h : ∀ s, HasAffineSign f s x ↔ HasAffineSign f s y) :
    (f.eval x < 0 ↔ f.eval y < 0) := h .negative

theorem sameSigns_preserves_eq_zero {n : ℕ} {f : RealAffineForm n}
    {x y : Fin n → ℝ} (h : ∀ s, HasAffineSign f s x ↔ HasAffineSign f s y) :
    (f.eval x = 0 ↔ f.eval y = 0) := h .zero

theorem sameSigns_preserves_pos {n : ℕ} {f : RealAffineForm n}
    {x y : Fin n → ℝ} (h : ∀ s, HasAffineSign f s x ↔ HasAffineSign f s y) :
    (0 < f.eval x ↔ 0 < f.eval y) := h .positive

theorem sameSigns_preserves_nonnegative {n : ℕ} {f : RealAffineForm n}
    {x y : Fin n → ℝ} (h : ∀ s, HasAffineSign f s x ↔ HasAffineSign f s y) :
    (0 ≤ f.eval x ↔ 0 ≤ f.eval y) := by
  rw [← not_lt, ← not_lt]
  exact not_congr (sameSigns_preserves_lt_zero h)

theorem constraint_eval_signInvariant [Fintype Var] {n : ℕ}
    (p : LinearConstraint Var) (v : Var → RealAffineForm n)
    {x y : Fin n → ℝ}
    (h : SameSignsOnList (constraintAffineAtoms v p) x y) :
    (p.eval (evalAffineValuation v x) ↔
      p.eval (evalAffineValuation v y)) := by
  induction p with
  | truth => simp [LinearConstraint.eval]
  | lt e c =>
      have hs := h ((affineLinearExpression e v).sub (.const n c))
        (by simp [constraintAffineAtoms])
      have hz := sameSigns_preserves_lt_zero hs
      simpa [LinearConstraint.eval] using hz
  | eq e c =>
      have hs := h ((affineLinearExpression e v).sub (.const n c))
        (by simp [constraintAffineAtoms])
      have hz := sameSigns_preserves_eq_zero hs
      constructor
      · intro heq
        have hxzero : ((affineLinearExpression e v).sub
            (.const n c)).eval x = 0 := by simpa using sub_eq_zero.mpr heq
        have hyzero := hz.mp hxzero
        apply sub_eq_zero.mp
        simpa using hyzero
      · intro heq
        have hyzero : ((affineLinearExpression e v).sub
            (.const n c)).eval y = 0 := by simpa using sub_eq_zero.mpr heq
        have hxzero := hz.mpr hyzero
        apply sub_eq_zero.mp
        simpa using hxzero
  | gt e c =>
      have hs := h ((affineLinearExpression e v).sub (.const n c))
        (by simp [constraintAffineAtoms])
      have hz := sameSigns_preserves_pos hs
      simpa [LinearConstraint.eval] using hz
  | not p ih =>
      exact not_congr (ih h)
  | and p q ihp ihq =>
      constructor <;> rintro ⟨hp, hq⟩
      · exact ⟨(ihp (sameSignsOnList_mono (by simp [constraintAffineAtoms]) h)).mp hp,
          (ihq (sameSignsOnList_mono (by simp [constraintAffineAtoms]) h)).mp hq⟩
      · exact ⟨(ihp (sameSignsOnList_mono (by simp [constraintAffineAtoms]) h)).mpr hp,
          (ihq (sameSignsOnList_mono (by simp [constraintAffineAtoms]) h)).mpr hq⟩
  | or p q ihp ihq =>
      constructor
      · rintro (hp | hq)
        · exact Or.inl ((ihp (sameSignsOnList_mono (by simp [constraintAffineAtoms]) h)).mp hp)
        · exact Or.inr ((ihq (sameSignsOnList_mono (by simp [constraintAffineAtoms]) h)).mp hq)
      · rintro (hp | hq)
        · exact Or.inl ((ihp (sameSignsOnList_mono (by simp [constraintAffineAtoms]) h)).mpr hp)
        · exact Or.inr ((ihq (sameSignsOnList_mono (by simp [constraintAffineAtoms]) h)).mpr hq)

abbrev LHAEdgePair (EdgeId : Type) := List EdgeId × List EdgeId

abbrev ShapeSegment (s : LHAEdgePair EdgeId) :=
  Fin s.1.length ⊕ Fin s.2.length

abbrev LHAWitnessIndex (m : ℕ) (Var : Type) (s : LHAEdgePair EdgeId) :=
  Fin m ⊕ (ShapeSegment s ⊕ (ShapeSegment s × Var))

abbrev LHAWitnessDimension [Fintype Var]
    (m : ℕ) (s : LHAEdgePair EdgeId) :=
  Fintype.card (LHAWitnessIndex m Var s)

noncomputable def lhaWitnessEquiv [Fintype Var]
    (m : ℕ) (s : LHAEdgePair EdgeId) :
    LHAWitnessIndex m Var s ≃ Fin (LHAWitnessDimension (Var := Var) m s) :=
  Fintype.equivFin _

def lhaWitnessForm [Fintype Var] (m : ℕ) (s : LHAEdgePair EdgeId)
    (i : LHAWitnessIndex m Var s) :
    RealAffineForm (LHAWitnessDimension (Var := Var) m s) :=
  ⟨LinearMap.proj (lhaWitnessEquiv m s i), 0⟩

def lhaParameterForm [Fintype Var] (m : ℕ) (s : LHAEdgePair EdgeId)
    (i : Fin m) : RealAffineForm (LHAWitnessDimension (Var := Var) m s) :=
  lhaWitnessForm m s (.inl i)

def lhaDurationForm [Fintype Var] (m : ℕ) (s : LHAEdgePair EdgeId)
    (j : ShapeSegment s) : RealAffineForm (LHAWitnessDimension (Var := Var) m s) :=
  lhaWitnessForm m s (.inr (.inl j))

def lhaIncrementForm [Fintype Var] (m : ℕ) (s : LHAEdgePair EdgeId)
    (j : ShapeSegment s) (x : Var) :
    RealAffineForm (LHAWitnessDimension (Var := Var) m s) :=
  lhaWitnessForm m s (.inr (.inr (j, x)))

@[simp] theorem lhaWitnessForm_eval [Fintype Var]
    (m : ℕ) (s : LHAEdgePair EdgeId) (i : LHAWitnessIndex m Var s)
    (z : Fin (LHAWitnessDimension (Var := Var) m s) → ℝ) :
    (lhaWitnessForm m s i).eval z = z (lhaWitnessEquiv m s i) := by
  simp [lhaWitnessForm, RealAffineForm.eval]

def keyedPrefix (s : LHAEdgePair EdgeId) :
    List (EdgeId × ShapeSegment s) :=
  List.ofFn fun i => (s.1.get i, Sum.inl i)

def keyedSuffix (s : LHAEdgePair EdgeId) :
    List (EdgeId × ShapeSegment s) :=
  List.ofFn fun i => (s.2.get i, Sum.inr i)

def affineZeroValuation (n : ℕ) : Var → RealAffineForm n :=
  fun _ => .const n 0

def affineAdvanceByIncrement {n : ℕ} (v : Var → RealAffineForm n)
    (inc : Var → RealAffineForm n) : Var → RealAffineForm n :=
  fun x => (v x).add (inc x)

def affineAssignment [Fintype Var] {n : ℕ}
    (a : LinearAssignment Var) (v : Var → RealAffineForm n) :
    Var → RealAffineForm n :=
  fun x =>
    { linear := Finset.univ.sum fun y => (a.matrix x y : ℝ) • (v y).linear
      offset := (Finset.univ.sum fun y => (a.matrix x y : ℝ) * (v y).offset) +
        a.offset x }

@[simp] theorem affineAssignment_eval [Fintype Var] {n : ℕ}
    (a : LinearAssignment Var) (v : Var → RealAffineForm n)
    (z : Fin n → ℝ) :
    evalAffineValuation (affineAssignment a v) z =
      a.apply (evalAffineValuation v z) := by
  funext x
  let e : LinearExpression Var := ⟨a.matrix x⟩
  calc
    (affineAssignment a v x).eval z =
        (affineLinearExpression e v).eval z + a.offset x := by
      simp only [affineAssignment, affineLinearExpression, RealAffineForm.eval,
        LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, e]
      ring
    _ = e.eval (evalAffineValuation v z) + a.offset x := by
      rw [affineLinearExpression_eval]
    _ = a.apply (evalAffineValuation v z) x := by
      rfl

structure AffineRunState (n : ℕ) (Loc Var : Type) where
  location : Loc
  valuation : Var → RealAffineForm n
  observed : RealAffineForm n

def affineStepEndpoint [Fintype Var]
    (m : ℕ) (s : LHAEdgePair EdgeId) (j : ShapeSegment s)
    (st : AffineRunState (LHAWitnessDimension (Var := Var) m s) Loc Var) :
    Var → RealAffineForm (LHAWitnessDimension (Var := Var) m s) :=
  affineAdvanceByIncrement st.valuation (lhaIncrementForm m s j)

def affineObservedAfter [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (m : ℕ) (s : LHAEdgePair EdgeId) (j : ShapeSegment s)
    (st : AffineRunState (LHAWitnessDimension (Var := Var) m s) Loc Var) :
    RealAffineForm (LHAWitnessDimension (Var := Var) m s) :=
  if A.observable st.location then st.observed.add (lhaDurationForm m s j)
  else st.observed

def affineStateAfterStep [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (m : ℕ) (s : LHAEdgePair EdgeId)
    (st : AffineRunState (LHAWitnessDimension (Var := Var) m s) Loc Var)
    (ej : EdgeId × ShapeSegment s) :
    AffineRunState (LHAWitnessDimension (Var := Var) m s) Loc Var where
  location := (A.edge ej.1).target
  valuation := affineAssignment (A.edge ej.1).assignment
    (affineStepEndpoint m s ej.2 st)
  observed := affineObservedAfter A m s ej.2 st

def affineStateAfterRun [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (m : ℕ) (s : LHAEdgePair EdgeId) :
    AffineRunState (LHAWitnessDimension (Var := Var) m s) Loc Var →
      List (EdgeId × ShapeSegment s) →
      AffineRunState (LHAWitnessDimension (Var := Var) m s) Loc Var
  | st, [] => st
  | st, ej :: rest =>
      affineStateAfterRun A m s (affineStateAfterStep A m s st ej) rest

def initialAffineRunState [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (m : ℕ) (s : LHAEdgePair EdgeId) :
    AffineRunState (LHAWitnessDimension (Var := Var) m s) Loc Var :=
  ⟨A.initial, affineZeroValuation _, .const _ 0⟩

abbrev AffineTimedTarget (n : ℕ) (Label : Type) :=
  List (Label × RealAffineForm n)

def rateAtoms [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (m : ℕ) (s : LHAEdgePair EdgeId) (j : ShapeSegment s) (q : Loc) :
    List (RealAffineForm (LHAWitnessDimension (Var := Var) m s)) :=
  (Finset.univ.toList.map fun x =>
    (lhaIncrementForm m s j x).sub
      ((lhaDurationForm m s j).smul (A.lowerRate q x))) ++
  (Finset.univ.toList.map fun x =>
    ((lhaDurationForm m s j).smul (A.upperRate q x)).sub
      (lhaIncrementForm m s j x))

def affineRunAtoms [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (m : ℕ) (s : LHAEdgePair EdgeId) :
    AffineRunState (LHAWitnessDimension (Var := Var) m s) Loc Var →
      List (EdgeId × ShapeSegment s) →
      AffineTimedTarget (LHAWitnessDimension (Var := Var) m s) Label →
      List (RealAffineForm (LHAWitnessDimension (Var := Var) m s))
  | _, [], _ => []
  | st, ej :: rest, target =>
      let endpoint := affineStepEndpoint m s ej.2 st
      let st' := affineStateAfterStep A m s st ej
      let localAtoms := [lhaDurationForm m s ej.2] ++
        rateAtoms A m s ej.2 st.location ++
        constraintAffineAtoms endpoint (A.edge ej.1).guard
      match (A.edge ej.1).label, target with
      | none, _ => localAtoms ++ affineRunAtoms A m s st' rest target
      | some _, [] => localAtoms
      | some _, (_, t) :: target' =>
          localAtoms ++ [st'.observed.sub t] ++
            affineRunAtoms A m s st' rest target'

def AffineRateValid [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (m : ℕ) (s : LHAEdgePair EdgeId) (j : ShapeSegment s) (q : Loc)
    (z : Fin (LHAWitnessDimension (Var := Var) m s) → ℝ) : Prop :=
  0 ≤ (lhaDurationForm m s j).eval z ∧
  ∀ x,
    (A.lowerRate q x : ℝ) * (lhaDurationForm m s j).eval z ≤
      (lhaIncrementForm m s j x).eval z ∧
    (lhaIncrementForm m s j x).eval z ≤
      (A.upperRate q x : ℝ) * (lhaDurationForm m s j).eval z

def AffineRunValid [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (m : ℕ) (s : LHAEdgePair EdgeId) :
    AffineRunState (LHAWitnessDimension (Var := Var) m s) Loc Var →
      List (EdgeId × ShapeSegment s) →
      AffineTimedTarget (LHAWitnessDimension (Var := Var) m s) Label →
      (Fin (LHAWitnessDimension (Var := Var) m s) → ℝ) → Prop
  | _, [], target, _ => target = []
  | st, ej :: rest, target, z =>
      (A.edge ej.1).source = st.location ∧
      AffineRateValid A m s ej.2 st.location z ∧
      (A.edge ej.1).guard.eval
        (evalAffineValuation (affineStepEndpoint m s ej.2 st) z) ∧
      match (A.edge ej.1).label, target with
      | none, _ => AffineRunValid A m s
          (affineStateAfterStep A m s st ej) rest target z
      | some _, [] => False
      | some a, (b, t) :: target' =>
          a = b ∧
          (affineStateAfterStep A m s st ej).observed.eval z = t.eval z ∧
          AffineRunValid A m s
            (affineStateAfterStep A m s st ej) rest target' z

theorem affineRateValid_signInvariant [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (m : ℕ) (s : LHAEdgePair EdgeId) (j : ShapeSegment s) (q : Loc)
    {x y : Fin (LHAWitnessDimension (Var := Var) m s) → ℝ}
    (h : SameSignsOnList
      ([lhaDurationForm m s j] ++ rateAtoms A m s j q) x y) :
    (AffineRateValid A m s j q x ↔ AffineRateValid A m s j q y) := by
  have hdSigns : ∀ t, HasAffineSign (lhaDurationForm m s j) t x ↔
      HasAffineSign (lhaDurationForm m s j) t y :=
    h _ (by simp)
  have hd := sameSigns_preserves_nonnegative hdSigns
  constructor
  · rintro ⟨hdx, hrx⟩
    refine ⟨hd.mp hdx, ?_⟩
    intro v
    rcases hrx v with ⟨hlow, hupp⟩
    let lowForm := (lhaIncrementForm m s j v).sub
      ((lhaDurationForm m s j).smul (A.lowerRate q v))
    let upperForm := ((lhaDurationForm m s j).smul
      (A.upperRate q v)).sub (lhaIncrementForm m s j v)
    have hlowSigns : ∀ t, HasAffineSign lowForm t x ↔
        HasAffineSign lowForm t y := by
      intro t
      apply h
      simp [rateAtoms, lowForm]
    have huppSigns : ∀ t, HasAffineSign upperForm t x ↔
        HasAffineSign upperForm t y := by
      intro t
      apply h
      simp [rateAtoms, upperForm]
    have hlow' := (sameSigns_preserves_nonnegative hlowSigns).mp
      (show 0 ≤ lowForm.eval x by simp [lowForm]; linarith)
    have hupp' := (sameSigns_preserves_nonnegative huppSigns).mp
      (show 0 ≤ upperForm.eval x by simp [upperForm]; linarith)
    constructor <;> simp [lowForm, upperForm] at hlow' hupp' ⊢ <;> linarith
  · rintro ⟨hdy, hry⟩
    refine ⟨hd.mpr hdy, ?_⟩
    intro v
    rcases hry v with ⟨hlow, hupp⟩
    let lowForm := (lhaIncrementForm m s j v).sub
      ((lhaDurationForm m s j).smul (A.lowerRate q v))
    let upperForm := ((lhaDurationForm m s j).smul
      (A.upperRate q v)).sub (lhaIncrementForm m s j v)
    have hlowSigns : ∀ t, HasAffineSign lowForm t x ↔
        HasAffineSign lowForm t y := by
      intro t
      apply h
      simp [rateAtoms, lowForm]
    have huppSigns : ∀ t, HasAffineSign upperForm t x ↔
        HasAffineSign upperForm t y := by
      intro t
      apply h
      simp [rateAtoms, upperForm]
    have hlow' := (sameSigns_preserves_nonnegative hlowSigns).mpr
      (show 0 ≤ lowForm.eval y by simp [lowForm]; linarith)
    have hupp' := (sameSigns_preserves_nonnegative huppSigns).mpr
      (show 0 ≤ upperForm.eval y by simp [upperForm]; linarith)
    constructor <;> simp [lowForm, upperForm] at hlow' hupp' ⊢ <;> linarith

theorem affineRunValid_signInvariant [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (m : ℕ) (s : LHAEdgePair EdgeId)
    (st : AffineRunState (LHAWitnessDimension (Var := Var) m s) Loc Var)
    (steps : List (EdgeId × ShapeSegment s))
    (target : AffineTimedTarget (LHAWitnessDimension (Var := Var) m s) Label)
    {x y : Fin (LHAWitnessDimension (Var := Var) m s) → ℝ}
    (h : SameSignsOnList (affineRunAtoms A m s st steps target) x y) :
    (AffineRunValid A m s st steps target x ↔
      AffineRunValid A m s st steps target y) := by
  induction steps generalizing st target with
  | nil => simp [AffineRunValid]
  | cons ej rest ih =>
      let endpoint := affineStepEndpoint m s ej.2 st
      let st' := affineStateAfterStep A m s st ej
      have hlocal :
          ([lhaDurationForm m s ej.2] ++
            rateAtoms A m s ej.2 st.location ++
            constraintAffineAtoms endpoint (A.edge ej.1).guard) ⊆
          affineRunAtoms A m s st (ej :: rest) target := by
        intro f hf
        cases hlabel : (A.edge ej.1).label <;> cases target <;>
          simp only [affineRunAtoms, hlabel, List.mem_append,
            List.mem_singleton] at hf ⊢ <;> aesop
      have hrate : AffineRateValid A m s ej.2 st.location x ↔
          AffineRateValid A m s ej.2 st.location y := by
        apply affineRateValid_signInvariant
        apply sameSignsOnList_mono _ h
        intro f hf
        apply hlocal
        simpa using List.mem_append_left
          (constraintAffineAtoms endpoint (A.edge ej.1).guard) hf
      have hguard :
          (A.edge ej.1).guard.eval (evalAffineValuation endpoint x) ↔
          (A.edge ej.1).guard.eval (evalAffineValuation endpoint y) := by
        apply constraint_eval_signInvariant
        apply sameSignsOnList_mono _ h
        intro f hf
        apply hlocal
        simp [hf]
      cases hlabel : (A.edge ej.1).label with
      | none =>
          have htail := ih st' target (sameSignsOnList_mono (by
            intro f hf
            simp [affineRunAtoms, hlabel, st', hf]) h)
          simp only [AffineRunValid, hlabel]
          exact and_congr Iff.rfl (and_congr hrate (and_congr hguard htail))
      | some a =>
          cases target with
          | nil => simp [AffineRunValid, hlabel, hrate]
          | cons bt target' =>
              rcases bt with ⟨b, t⟩
              let timeForm := st'.observed.sub t
              have htimeSigns : ∀ u, HasAffineSign timeForm u x ↔
                  HasAffineSign timeForm u y := by
                intro u
                apply h
                simp [affineRunAtoms, hlabel, timeForm, st']
              have htimeZero := sameSigns_preserves_eq_zero htimeSigns
              have htime : (st'.observed.eval x = t.eval x ↔
                  st'.observed.eval y = t.eval y) := by
                constructor
                · intro hxy
                  have : timeForm.eval x = 0 := by simp [timeForm, hxy]
                  have := htimeZero.mp this
                  apply sub_eq_zero.mp
                  simpa [timeForm] using this
                · intro hxy
                  have : timeForm.eval y = 0 := by simp [timeForm, hxy]
                  have := htimeZero.mpr this
                  apply sub_eq_zero.mp
                  simpa [timeForm] using this
              have htail := ih st' target' (sameSignsOnList_mono (by
                intro f hf
                simp [affineRunAtoms, hlabel, st', hf]) h)
              simp only [AffineRunValid, hlabel]
              exact and_congr Iff.rfl
                (and_congr hrate (and_congr hguard
                  (and_congr Iff.rfl (and_congr htime htail))))

def slopeFromIncrement [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId) (q : Loc)
    (d : ℝ) (inc : LHValuation Var) : LHValuation Var :=
  if d = 0 then fun x => A.lowerRate q x else fun x => inc x / d

theorem increment_eq_zero_of_zero_duration [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId) (q : Loc)
    {inc : LHValuation Var}
    (hbounds : ∀ x, (A.lowerRate q x : ℝ) * 0 ≤ inc x ∧
      inc x ≤ (A.upperRate q x : ℝ) * 0) : inc = 0 := by
  funext x
  have := hbounds x
  simp only [mul_zero] at this
  exact le_antisymm this.2 this.1

theorem slopeFromIncrement_admissible [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId) (q : Loc)
    {d : ℝ} {inc : LHValuation Var} (hd : 0 ≤ d)
    (hbounds : ∀ x, (A.lowerRate q x : ℝ) * d ≤ inc x ∧
      inc x ≤ (A.upperRate q x : ℝ) * d) :
    AdmissibleSlope A q (slopeFromIncrement A q d inc) := by
  intro x
  by_cases hzero : d = 0
  · simp [slopeFromIncrement, hzero]
    exact_mod_cast A.rateBounds q x
  · have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hzero)
    rcases hbounds x with ⟨hlow, hupp⟩
    simp only [slopeFromIncrement, hzero, ite_false]
    constructor
    · exact (le_div_iff₀ hdpos).2 hlow
    · exact (div_le_iff₀ hdpos).2 hupp

theorem slopeFromIncrement_mul_duration [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId) (q : Loc)
    {d : ℝ} {inc : LHValuation Var} (_hd : 0 ≤ d)
    (hbounds : ∀ x, (A.lowerRate q x : ℝ) * d ≤ inc x ∧
      inc x ≤ (A.upperRate q x : ℝ) * d) :
    ∀ x, slopeFromIncrement A q d inc x * d = inc x := by
  intro x
  by_cases hzero : d = 0
  · have hinc := congrFun (increment_eq_zero_of_zero_duration A q (by
      simpa [hzero] using hbounds)) x
    simp [hzero, hinc]
  · simp only [slopeFromIncrement, hzero, ite_false]
    exact div_mul_cancel₀ (inc x) hzero

def evalAffineTarget {n : ℕ} (target : AffineTimedTarget n Label)
    (z : Fin n → ℝ) : AbsoluteTimedWord Label :=
  target.map fun entry => ⟨entry.2.eval z, entry.1⟩

def affineStateConfig {n : ℕ} (st : AffineRunState n Loc Var)
    (z : Fin n → ℝ) : LHAConfig Loc Var :=
  ⟨st.location, evalAffineValuation st.valuation z⟩

theorem affineStepEndpoint_eval [Fintype Var]
    (m : ℕ) (s : LHAEdgePair EdgeId) (j : ShapeSegment s)
    (st : AffineRunState (LHAWitnessDimension (Var := Var) m s) Loc Var)
    (z : Fin (LHAWitnessDimension (Var := Var) m s) → ℝ) :
    evalAffineValuation (affineStepEndpoint m s j st) z =
      fun x => evalAffineValuation st.valuation z x +
        (lhaIncrementForm m s j x).eval z := by
  funext x
  simp [affineStepEndpoint, affineAdvanceByIncrement, evalAffineValuation]

theorem affineObservedAfter_eval [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (m : ℕ) (s : LHAEdgePair EdgeId) (j : ShapeSegment s)
    (st : AffineRunState (LHAWitnessDimension (Var := Var) m s) Loc Var)
    (z : Fin (LHAWitnessDimension (Var := Var) m s) → ℝ) :
    (affineObservedAfter A m s j st).eval z =
      st.observed.eval z +
        (if A.observable st.location then
          (lhaDurationForm m s j).eval z else 0) := by
  simp [affineObservedAfter]
  split <;> simp_all

theorem affineRunValid_to_observedRuns [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (hfree : InvariantFree A)
    (m : ℕ) (s : LHAEdgePair EdgeId)
    (st : AffineRunState (LHAWitnessDimension (Var := Var) m s) Loc Var)
    (steps : List (EdgeId × ShapeSegment s))
    (target : AffineTimedTarget (LHAWitnessDimension (Var := Var) m s) Label)
    (z : Fin (LHAWitnessDimension (Var := Var) m s) → ℝ)
    (hvalid : AffineRunValid A m s st steps target z) :
    LHAObservedRuns A (affineStateConfig st z) (st.observed.eval z)
      (evalAffineTarget target z)
      (affineStateConfig (affineStateAfterRun A m s st steps) z)
      ((affineStateAfterRun A m s st steps).observed.eval z) := by
  induction steps generalizing st target with
  | nil =>
      simp only [AffineRunValid] at hvalid
      subst target
      exact LHAObservedRuns.nil _ _
  | cons ej rest ih =>
      rcases hvalid with ⟨hsource, hrate, hguard, htail⟩
      rcases hrate with ⟨hd, hbounds⟩
      let d := (lhaDurationForm m s ej.2).eval z
      let inc : LHValuation Var := fun x => (lhaIncrementForm m s ej.2 x).eval z
      let slope := slopeFromIncrement A st.location d inc
      let seg : LHASegment Var EdgeId :=
        ⟨d, hd, slope, ej.1⟩
      let st' := affineStateAfterStep A m s st ej
      have hslope : AdmissibleSlope A st.location slope :=
        slopeFromIncrement_admissible A st.location hd hbounds
      have hmul : ∀ x, slope x * d = inc x :=
        slopeFromIncrement_mul_duration A st.location hd hbounds
      have hadvance :
          advanceAtSlope (evalAffineValuation st.valuation z) slope d =
            evalAffineValuation (affineStepEndpoint m s ej.2 st) z := by
        funext x
        rw [affineStepEndpoint_eval]
        simp only [advanceAtSlope]
        rw [hmul]
      have hstep : LHASegmentStep A (affineStateConfig st z) seg
          (affineStateConfig st' z) := by
        refine ⟨⟨hd, hslope, ?_⟩, hsource, ?_, rfl, ?_, ?_⟩
        · intro u hu0 hud
          rw [hfree]
          trivial
        · simpa [seg, hadvance, affineStateConfig] using hguard
        · simp only [affineStateConfig, st', affineStateAfterStep]
          rw [affineAssignment_eval]
          exact congrArg ((A.edge ej.1).assignment.apply) hadvance.symm
        · rw [hfree]
          trivial
      have htupdate :
          st.observed.eval z + segmentObservedDuration A seg =
            st'.observed.eval z := by
        change st.observed.eval z + segmentObservedDuration A seg =
          (affineObservedAfter A m s ej.2 st).eval z
        rw [affineObservedAfter_eval]
        simp only [segmentObservedDuration, seg, d]
        split <;> simp_all
      cases hlabel : (A.edge ej.1).label with
      | none =>
          simp only [hlabel] at htail
          have hrec := ih st' target htail
          rw [← htupdate] at hrec
          exact LHAObservedRuns.silent seg hstep hlabel hrec
      | some a =>
          cases target with
          | nil =>
              simp only [hlabel] at htail
          | cons bt target' =>
              rcases bt with ⟨b, tform⟩
              simp only [hlabel] at htail
              rcases htail with ⟨hab, htime, hrest⟩
              subst b
              have hrec := ih st' target' hrest
              rw [← htupdate] at hrec
              have hhead : st.observed.eval z +
                    segmentObservedDuration A seg = tform.eval z := by
                rw [htupdate]
                exact htime
              have hvis := LHAObservedRuns.visible seg hstep hlabel hrec
              simpa [evalAffineTarget, hhead, affineStateAfterRun, st'] using hvis

def parameterCoordinateForm (m : ℕ) (i : Fin m) : RealAffineForm m :=
  ⟨LinearMap.proj i, 0⟩

def pairPerturbationAffineForm {m : ℕ} (z : PairIndex m) : RealAffineForm m :=
  if z.2 then (parameterCoordinateForm m z.1).smul (1 / 4 : ℝ)
  else (parameterCoordinateForm m z.1).smul (-1 / 4 : ℝ)

def pairedScheduleAffineForm {m : ℕ}
    (i : Fin (Fintype.card (PairIndex m))) : RealAffineForm m :=
  (RealAffineForm.const m (2 * (i.val : ℝ) + 1)).add
    (pairPerturbationAffineForm ((pairEquiv m).symm i))

def pairedEndpointAffineForm {m : ℕ}
    (i : Fin (Fintype.card (PairIndex m) + 1)) : RealAffineForm m :=
  if h : i.val < Fintype.card (PairIndex m) then
    pairedScheduleAffineForm ⟨i.val, h⟩
  else .const m (pairedEndTime m)

@[simp] theorem parameterCoordinateForm_eval (m : ℕ) (i : Fin m)
    (p : Fin m → ℝ) : (parameterCoordinateForm m i).eval p = p i := by
  simp [parameterCoordinateForm, RealAffineForm.eval]

theorem pairPerturbationAffineForm_eval {m : ℕ} (z : PairIndex m)
    (p : Fin m → ℝ) :
    (pairPerturbationAffineForm z).eval p = pairPerturbation p z := by
  rcases z with ⟨i, b⟩
  cases b <;> simp [pairPerturbationAffineForm, pairPerturbation] <;> ring

theorem pairedScheduleAffineForm_eval {m : ℕ}
    (i : Fin (Fintype.card (PairIndex m))) (p : Fin m → ℝ) :
    (pairedScheduleAffineForm i).eval p = pairedSchedule p i := by
  rw [pairedScheduleAffineForm, RealAffineForm.eval_add,
    RealAffineForm.eval_const, pairPerturbationAffineForm_eval]
  rfl

theorem pairedEndpointAffineForm_eval {m : ℕ}
    (i : Fin (Fintype.card (PairIndex m) + 1)) (p : Fin m → ℝ) :
    (pairedEndpointAffineForm i).eval p = pairedScheduleWithEndpoint p i := by
  by_cases h : i.val < Fintype.card (PairIndex m)
  · rw [pairedEndpointAffineForm, dite_eq_left h,
      pairedScheduleWithEndpoint, dite_eq_left h, pairedScheduleAffineForm_eval]
  · rw [pairedEndpointAffineForm, dite_eq_right h,
      pairedScheduleWithEndpoint, dite_eq_right h, RealAffineForm.eval_const]

def RealAffineForm.compMap {n m : ℕ} (f : RealAffineForm m)
    (g : RealAffineMap n m) : RealAffineForm n :=
  ⟨f.linear.comp g.linear, f.linear g.offset + f.offset⟩

@[simp] theorem RealAffineForm.compMap_eval {n m : ℕ}
    (f : RealAffineForm m) (g : RealAffineMap n m) (z : Fin n → ℝ) :
    (f.compMap g).eval z = f.eval (g.apply z) := by
  simp [RealAffineForm.compMap, RealAffineForm.eval, RealAffineMap.apply]
  ring

def lhaParameterMap [Fintype Var] (m : ℕ) (s : LHAEdgePair EdgeId) :
    RealAffineMap (LHAWitnessDimension (Var := Var) m s) m :=
  affineFormsToMap (lhaParameterForm (Var := Var) m s)

def liftedPairedEndpointForm [Fintype Var]
    (m : ℕ) (s : LHAEdgePair EdgeId)
    (i : Fin (Fintype.card (PairIndex m) + 1)) :
    RealAffineForm (LHAWitnessDimension (Var := Var) m s) :=
  (pairedEndpointAffineForm i).compMap (lhaParameterMap (Var := Var) m s)

def pairedArrivalTarget [Fintype Var]
    (m : ℕ) (s : LHAEdgePair EdgeId) :
    AffineTimedTarget (LHAWitnessDimension (Var := Var) m s)
      Common.Labels.QueueLabel :=
  List.ofFn fun i => (Common.Labels.QueueLabel.arrival,
    liftedPairedEndpointForm (Var := Var) m s i)

def pairedDepartureTarget [Fintype Var]
    (m : ℕ) (s : LHAEdgePair EdgeId) :
    AffineTimedTarget (LHAWitnessDimension (Var := Var) m s)
      Common.Labels.QueueLabel :=
  List.ofFn fun i => (Common.Labels.QueueLabel.departure,
    (liftedPairedEndpointForm (Var := Var) m s i).add
      (.const _ (pairedLatency m)))

def pairedMidState [Fintype Var]
    (A : LinearHybridAutomaton Loc Var
      Common.Labels.QueueLabel EdgeId)
    (m : ℕ) (s : LHAEdgePair EdgeId) :=
  affineStateAfterRun A m s (initialAffineRunState A m s) (keyedPrefix s)

def pairedFinalState [Fintype Var]
    (A : LinearHybridAutomaton Loc Var
      Common.Labels.QueueLabel EdgeId)
    (m : ℕ) (s : LHAEdgePair EdgeId) :=
  affineStateAfterRun A m s (pairedMidState A m s) (keyedSuffix s)

def pairedRunValid [Fintype Var]
    (A : LinearHybridAutomaton Loc Var
      Common.Labels.QueueLabel EdgeId)
    (m : ℕ) (s : LHAEdgePair EdgeId)
    (z : Fin (LHAWitnessDimension (Var := Var) m s) → ℝ) : Prop :=
  AffineRunValid A m s (initialAffineRunState A m s) (keyedPrefix s)
      (pairedArrivalTarget (Var := Var) m s) z ∧
  AffineRunValid A m s (pairedMidState A m s) (keyedSuffix s)
      (pairedDepartureTarget (Var := Var) m s) z ∧
  A.accepting (pairedFinalState A m s).location

def pairedRunAtoms [Fintype Var]
    (A : LinearHybridAutomaton Loc Var
      Common.Labels.QueueLabel EdgeId)
    (m : ℕ) (s : LHAEdgePair EdgeId) :
    List (RealAffineForm (LHAWitnessDimension (Var := Var) m s)) :=
  affineRunAtoms A m s (initialAffineRunState A m s) (keyedPrefix s)
      (pairedArrivalTarget (Var := Var) m s) ++
  affineRunAtoms A m s (pairedMidState A m s) (keyedSuffix s)
      (pairedDepartureTarget (Var := Var) m s)

theorem pairedRunValid_signInvariant [Fintype Var]
    (A : LinearHybridAutomaton Loc Var
      Common.Labels.QueueLabel EdgeId)
    (m : ℕ) (s : LHAEdgePair EdgeId) :
    SignInvariant (fun i : Fin (pairedRunAtoms A m s).length =>
      (pairedRunAtoms A m s).get i) (pairedRunValid A m s) := by
  intro x y hsign
  have hlist : SameSignsOnList (pairedRunAtoms A m s) x y := by
    intro f hf t
    obtain ⟨i, hi⟩ := List.get_of_mem hf
    subst f
    exact hsign i t
  have hpre : SameSignsOnList
      (affineRunAtoms A m s (initialAffineRunState A m s) (keyedPrefix s)
        (pairedArrivalTarget (Var := Var) m s)) x y :=
    sameSignsOnList_mono (by simp [pairedRunAtoms]) hlist
  have hsuf : SameSignsOnList
      (affineRunAtoms A m s (pairedMidState A m s) (keyedSuffix s)
        (pairedDepartureTarget (Var := Var) m s)) x y :=
    sameSignsOnList_mono (by simp [pairedRunAtoms]) hlist
  have hp := affineRunValid_signInvariant A m s _ _ _ hpre
  have hs := affineRunValid_signInvariant A m s _ _ _ hsuf
  simp only [pairedRunValid]
  exact and_congr hp (and_congr hs Iff.rfl)

def pairedConfigForms {d : ℕ}
    (A : LinearHybridAutomaton Loc (Fin d)
      Common.Labels.QueueLabel EdgeId)
    (m : ℕ) (s : LHAEdgePair EdgeId) :
    Fin (d + 1) → RealAffineForm (LHAWitnessDimension (Var := Fin d) m s) :=
  fun i => if h : i.val < d then (pairedMidState A m s).valuation ⟨i.val, h⟩
    else (pairedMidState A m s).observed

def pairedAffineRelation {d : ℕ}
    (A : LinearHybridAutomaton Loc (Fin d)
      Common.Labels.QueueLabel EdgeId)
    (m : ℕ) (s : LHAEdgePair EdgeId) : FiniteAffineRunRelation m (d + 1) where
  witnessDimension := LHAWitnessDimension (Var := Fin d) m s
  atomCount := (pairedRunAtoms A m s).length
  atom := fun i => (pairedRunAtoms A m s).get i
  valid := pairedRunValid A m s
  valid_signInvariant := pairedRunValid_signInvariant A m s
  input := lhaParameterMap m s
  config := affineFormsToMap (pairedConfigForms A m s)

end

end LHA.Core
