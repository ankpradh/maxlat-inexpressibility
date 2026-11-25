module

public import STL.CountBlocks
public import Mathlib.Tactic.FinCases

/-! Five ordered phase intervals. Events occupy four separate intervals, and
the first interval supplies a common initial point. -/

@[expose] public section

namespace STL.RationalIntervals

noncomputable section

open Temporal.OrderEF

abbrev UnitInterval := STL.CountBlocks.UnitInterval
abbrev Phase := Sum UnitInterval (Sum UnitInterval
  (Sum UnitInterval (Sum UnitInterval UnitInterval)))

def phaseIndex : Phase → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr (.inl _))) => 3
  | .inr (.inr (.inr (.inr _))) => 4

def phaseLocal : Phase → UnitInterval
  | .inl x => x
  | .inr (.inl x) => x
  | .inr (.inr (.inl x)) => x
  | .inr (.inr (.inr (.inl x))) => x
  | .inr (.inr (.inr (.inr x))) => x

def phaseOf (i : Fin 5) (x : UnitInterval) : Phase :=
  if i.val = 0 then .inl x else
  if i.val = 1 then .inr (.inl x) else
  if i.val = 2 then .inr (.inr (.inl x)) else
  if i.val = 3 then .inr (.inr (.inr (.inl x))) else
  .inr (.inr (.inr (.inr x)))

@[simp] theorem phaseOf_index (i : Fin 5) (x : UnitInterval) :
    phaseIndex (phaseOf i x) = i.val := by
  fin_cases i <;> rfl

@[simp] theorem phaseOf_local (i : Fin 5) (x : UnitInterval) :
    phaseLocal (phaseOf i x) = x := by
  fin_cases i <;> rfl

def coord (p : Phase) : ℝ := ((phaseIndex p : ℝ) + phaseLocal p) / 5

theorem phaseIndex_lt (p : Phase) : phaseIndex p < 5 := by
  rcases p with x | x | x | x | x <;> norm_num [phaseIndex]

theorem coord_nonneg (p : Phase) : 0 ≤ coord p := by
  exact div_nonneg (add_nonneg (Nat.cast_nonneg _) (phaseLocal p).2.1) (by norm_num)

theorem coord_lt_one (p : Phase) : coord p < 1 := by
  have hi : (phaseIndex p : ℝ) ≤ 4 := by exact_mod_cast (Nat.le_of_lt_succ (phaseIndex_lt p))
  have hx := (phaseLocal p).2.2
  dsimp [coord]
  linarith

theorem coord_surjective (x : UnitInterval) : ∃ p : Phase, coord p = x := by
  let z : ℝ := 5 * (x : ℝ)
  let k : ℕ := ⌊z⌋₊
  have hz : 0 ≤ z := mul_nonneg (by norm_num) x.2.1
  have hk : (k : ℝ) ≤ z := Nat.floor_le hz
  have hk1 : z < (k : ℝ) + 1 := Nat.lt_floor_add_one z
  have hk5 : k < 5 := (Nat.floor_lt hz).mpr (by dsimp [z]; linarith [x.2.2])
  let y : UnitInterval := ⟨z - k, by constructor <;> linarith⟩
  refine ⟨phaseOf ⟨k, hk5⟩ y, ?_⟩
  simp only [coord, phaseOf_index, phaseOf_local]
  dsimp [y, z]
  ring

def initialPhase : Phase := .inl STL.CountBlocks.zeroUnit

@[simp] theorem coord_initial : coord initialPhase = 0 := by
  norm_num [coord, initialPhase, phaseIndex, phaseLocal, STL.CountBlocks.zeroUnit]

def mapLabel {Label Label' α : Type} (M : Model Label α) (f : Label → Label') :
    Model Label' α := ⟨fun x => f (M.label x), M.before⟩

def phaseModel {Label : Type} (cA cD : ℕ → Label) (N k d : ℕ) :
    Model (ℕ × Label) Phase :=
  (STL.CountBlocks.blockModel (fun _ => (0, cA 0)) 0 0).sum
  ((mapLabel (STL.CountBlocks.blockModel cA 0 k) (fun x => (1, x))).sum
  ((mapLabel (STL.CountBlocks.blockModel cA k (N - k)) (fun x => (2, x))).sum
  ((mapLabel (STL.CountBlocks.blockModel cD 0 d) (fun x => (3, x))).sum
    (mapLabel (STL.CountBlocks.blockModel cD d (N - d)) (fun x => (4, x))))))

theorem phaseModel_index {Label : Type} (cA cD : ℕ → Label) (N k d : ℕ)
    (p : Phase) : ((phaseModel cA cD N k d).label p).1 = phaseIndex p := by
  rcases p with x | x | x | x | x <;> rfl

theorem phaseModel_order {Label : Type} (cA cD : ℕ → Label) (N k d : ℕ)
    (p q : Phase) : (phaseModel cA cD N k d).before p q ↔ coord p < coord q := by
  rcases p with x | x | x | x | x <;>
    rcases q with y | y | y | y | y
  all_goals
    have hx0 := x.2.1
    have hx1 := x.2.2
    have hy0 := y.2.1
    have hy1 := y.2.2
    simp only [phaseModel, Model.sum, mapLabel, STL.CountBlocks.blockModel,
      coord, phaseIndex, phaseLocal, Nat.cast_ofNat]
    first
    | change ((x : ℝ) < y ↔ _)
      constructor <;> intro h <;> linarith
    | simp only [true_iff, false_iff]
      linarith

theorem EF.pullback {Label α β ι κ : Type} {M : Model Label α}
    {N : Model Label β} {q : ℕ} {P : Position ι α β}
    (h : EF M N q P) (f : κ → ι) :
    EF M N q ⟨P.left ∘ f, P.right ∘ f⟩ := by
  induction q generalizing ι κ with
  | zero => exact ⟨fun i => h.label (f i), fun i j => h.order (f i) (f j)⟩
  | succ q ih =>
      refine ⟨⟨fun i => h.1.label (f i), fun i j => h.1.order (f i) (f j)⟩, ?_, ?_⟩
      · intro a
        obtain ⟨b, hb⟩ := h.2.1 a
        refine ⟨b, ?_⟩
        have hr := ih hb (Option.map f)
        convert hr using 1
        ext i
        all_goals cases i <;> rfl
      · intro b
        obtain ⟨a, ha⟩ := h.2.2 b
        refine ⟨a, ?_⟩
        have hr := ih ha (Option.map f)
        convert hr using 1
        ext i
        all_goals cases i <;> rfl

theorem phase_EF {Label : Type} (cA cD : ℕ → Label) (q N r s d : ℕ)
    (hpre : EF (STL.CountBlocks.blockModel cA 0 r) (STL.CountBlocks.blockModel cA 0 s)
      q (emptyPosition _ _))
    (hpost : EF (STL.CountBlocks.blockModel cA r (N - r))
      (STL.CountBlocks.blockModel cA s (N - s)) q (emptyPosition _ _)) :
    EF (phaseModel cA cD N r d) (phaseModel cA cD N s d) q
      (Position.diagonal (fun _ : Unit => initialPhase)) := by
  have h0 := EF.refl (STL.CountBlocks.blockModel (fun _ => (0, cA 0)) 0 0)
    q (fun _ : Unit => STL.CountBlocks.zeroUnit)
  have h1 := STL.CountBlocks.EF.relabel hpre (fun x => (1, x))
  have h2 := STL.CountBlocks.EF.relabel hpost (fun x => (2, x))
  have h3 := EF.refl (mapLabel (STL.CountBlocks.blockModel cD 0 d) (fun x => (3, x)))
    q (Empty.elim)
  have h4 := EF.refl (mapLabel (STL.CountBlocks.blockModel cD d (N - d)) (fun x => (4, x)))
    q (Empty.elim)
  have h := h0.sum (h1.sum (h2.sum (h3.sum h4)))
  exact EF.pullback h (fun _ : Unit => Sum.inl ())

end

end STL.RationalIntervals
