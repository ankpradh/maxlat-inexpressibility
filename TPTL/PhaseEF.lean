module

public import TPTL.OrderEF
public import TPTL.PeriodLabels

/-!
# Full EF equivalence of unequal queue periods

Finite EF signatures give two different arrival-block lengths that cannot be
distinguished at a prescribed rank.  Ordered-sum composition then appends the
same departure block and the two common boundary points.
-/

@[expose] public section

namespace Temporal.TPTLPhaseEF

open Temporal DenseBlock TwoBlockTime OrderEF

noncomputable section

inductive PhaseLabel where
  | empty | arrival | departure
  deriving DecidableEq

instance : Fintype PhaseLabel where
  elems := {.empty, .arrival, .departure}
  complete x := by cases x <;> simp

def unitModel : Model PhaseLabel Unit where
  label _ := .empty
  before _ _ := False

def arrivalModel (n : ℕ) : Model PhaseLabel (DenseBlock.Point n) where
  label
    | .event _ => .arrival
    | .gap _ _ => .empty
  before := DenseBlock.Point.before

def departureModel (n : ℕ) : Model PhaseLabel (DenseBlock.Point n) where
  label
    | .event _ => .departure
    | .gap _ _ => .empty
  before := DenseBlock.Point.before

def phaseModel (a d : ℕ) : Model PhaseLabel (Phase a d) where
  label
    | .zero => .empty
    | .arrivals (.event _) => .arrival
    | .arrivals (.gap _ _) => .empty
    | .middle => .empty
    | .departures (.event _) => .departure
    | .departures (.gap _ _) => .empty
  before := Phase.before

abbrev AbstractPhase (a d : ℕ) :=
  Sum Unit (Sum (DenseBlock.Point a) (Sum Unit (DenseBlock.Point d)))

def abstractPhaseModel (a d : ℕ) : Model PhaseLabel (AbstractPhase a d) :=
  unitModel.sum ((arrivalModel a).sum (unitModel.sum (departureModel d)))

def phaseEquiv (a d : ℕ) : AbstractPhase a d ≃ Phase a d where
  toFun
    | .inl _ => .zero
    | .inr (.inl p) => .arrivals p
    | .inr (.inr (.inl _)) => .middle
    | .inr (.inr (.inr p)) => .departures p
  invFun
    | .zero => .inl ()
    | .arrivals p => .inr (.inl p)
    | .middle => .inr (.inr (.inl ()))
    | .departures p => .inr (.inr (.inr p))
  left_inv x := by
    rcases x with x | x
    · cases x; rfl
    · rcases x with x | x
      · rfl
      · rcases x with x | x
        · cases x; rfl
        · rfl
  right_inv x := by cases x <;> rfl

theorem phaseEquiv_label (a d : ℕ) (x : AbstractPhase a d) :
    (phaseModel a d).label (phaseEquiv a d x) =
      (abstractPhaseModel a d).label x := by
  rcases x with x | x
  · cases x; rfl
  · rcases x with x | x
    · cases x <;> rfl
    · rcases x with x | x
      · cases x; rfl
      · cases x <;> rfl

theorem phaseEquiv_order (a d : ℕ) (x y : AbstractPhase a d) :
    (phaseModel a d).before (phaseEquiv a d x) (phaseEquiv a d y) ↔
      (abstractPhaseModel a d).before x y := by
  rcases x with x | x
  · cases x
    rcases y with y | y
    · cases y; simp [phaseModel, abstractPhaseModel, Model.sum,
        phaseEquiv, Phase.before, Phase.coord, unitModel]
    · rcases y with y | y
      · simp [phaseModel, abstractPhaseModel, Model.sum, phaseEquiv,
          Phase.before, Phase.coord, Phase.arrivals_coord_pos]
        exact DenseBlock.Point.coord_pos y
      · rcases y with y | y
        · cases y; norm_num [phaseModel, abstractPhaseModel, Model.sum,
            phaseEquiv, Phase.before, Phase.coord]
        · simp [phaseModel, abstractPhaseModel, Model.sum, phaseEquiv,
            Phase.before, Phase.coord, DenseBlock.Point.coord_pos]
          nlinarith [DenseBlock.Point.coord_pos y]
  · rcases x with x | x
    · rcases y with y | y
      · cases y
        simp [phaseModel, abstractPhaseModel, Model.sum, phaseEquiv,
          Phase.before, Phase.coord, DenseBlock.Point.coord_pos]
        nlinarith [DenseBlock.Point.coord_pos x]
      · rcases y with y | y
        · simp [phaseModel, abstractPhaseModel, Model.sum, phaseEquiv,
            Phase.before, Phase.coord, DenseBlock.Point.before_iff_coord_lt]
          change x.coord / 2 < y.coord / 2 ↔ DenseBlock.Point.before x y
          rw [DenseBlock.Point.before_iff_coord_lt]
          constructor <;> intro h <;> nlinarith
        · rcases y with y | y
          · cases y
            simp [phaseModel, abstractPhaseModel, Model.sum, phaseEquiv,
              Phase.before, Phase.coord]
            nlinarith [DenseBlock.Point.coord_lt_one x]
          · simp [phaseModel, abstractPhaseModel, Model.sum, phaseEquiv,
              Phase.before, Phase.coord]
            nlinarith [DenseBlock.Point.coord_lt_one x,
              DenseBlock.Point.coord_pos y]
    · rcases x with x | x
      · cases x
        rcases y with y | y
        · cases y; norm_num [phaseModel, abstractPhaseModel, Model.sum,
            phaseEquiv, Phase.before, Phase.coord]
        · rcases y with y | y
          · simp [phaseModel, abstractPhaseModel, Model.sum, phaseEquiv,
              Phase.before, Phase.coord]
            nlinarith [DenseBlock.Point.coord_lt_one y]
          · rcases y with y | y
            · cases y; simp [phaseModel, abstractPhaseModel, Model.sum,
                phaseEquiv, Phase.before, Phase.coord, unitModel]
            · simp [phaseModel, abstractPhaseModel, Model.sum, phaseEquiv,
                Phase.before, Phase.coord]
              nlinarith [DenseBlock.Point.coord_pos y]
      · rcases y with y | y
        · cases y
          simp [phaseModel, abstractPhaseModel, Model.sum, phaseEquiv,
            Phase.before, Phase.coord, DenseBlock.Point.coord_pos]
          nlinarith [DenseBlock.Point.coord_pos x]
        · rcases y with y | y
          · simp [phaseModel, abstractPhaseModel, Model.sum, phaseEquiv,
              Phase.before, Phase.coord]
            nlinarith [DenseBlock.Point.coord_pos x,
              DenseBlock.Point.coord_lt_one y]
          · rcases y with y | y
            · cases y
              simp [phaseModel, abstractPhaseModel, Model.sum, phaseEquiv,
                Phase.before, Phase.coord]
              nlinarith [DenseBlock.Point.coord_pos x]
            · simp [phaseModel, abstractPhaseModel, Model.sum, phaseEquiv,
                Phase.before, Phase.coord, DenseBlock.Point.before_iff_coord_lt]
              change (1 + x.coord) / 2 < (1 + y.coord) / 2 ↔
                DenseBlock.Point.before x y
              rw [DenseBlock.Point.before_iff_coord_lt]
              constructor <;> intro h <;> nlinarith

def phaseModelIso (a d : ℕ) :
    ModelIso (abstractPhaseModel a d) (phaseModel a d) where
  equiv := phaseEquiv a d
  label := phaseEquiv_label a d
  order := phaseEquiv_order a d

def arrivalFamily (n : ℕ) : Σ α : Type, Model PhaseLabel α :=
  ⟨DenseBlock.Point (n + 1), arrivalModel (n + 1)⟩

def abstractStartIndex : Unit →
    Sum Unit (Sum Empty (Sum Empty Empty)) := fun _ => .inl ()

/-- At every rank there are a smaller positive arrival count `a` and a
larger count `b` such that the periods `(a,a)` and `(b,a)` are EF-equivalent
from their common initial point. -/
theorem exists_unequal_phase_ef (q : ℕ) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧
      EF (phaseModel a a) (phaseModel b a) q
        (Position.diagonal (fun _ : Unit => (.zero : Phase a a)) |>.map
          id (fun _ => (.zero : Phase b a))) := by
  obtain ⟨n, m, hnm, hsig⟩ :=
    finite_signature_pigeonhole q arrivalFamily
  let a := n + 1
  let b := m + 1
  have hab : a < b := by dsimp [a, b]; omega
  have hA : EF (arrivalModel a) (arrivalModel b) q
      (emptyPosition _ _) := by
    apply signature_eq_ef q
    dsimp [arrivalFamily, a, b] at hsig ⊢
    have hl : (emptyPosition (DenseBlock.Point (n + 1))
        (DenseBlock.Point (m + 1))).left =
        (Empty.elim : Empty → DenseBlock.Point (n + 1)) := Subsingleton.elim _ _
    have hr : (emptyPosition (DenseBlock.Point (n + 1))
        (DenseBlock.Point (m + 1))).right =
        (Empty.elim : Empty → DenseBlock.Point (m + 1)) := Subsingleton.elim _ _
    rw [hl, hr]
    exact hsig
  let emptyUnit : Empty → Unit := Empty.elim
  let emptyA : Empty → DenseBlock.Point a := Empty.elim
  let emptyB : Empty → DenseBlock.Point b := Empty.elim
  let emptyD : Empty → DenseBlock.Point a := Empty.elim
  have hD := EF.refl (departureModel a) q emptyD
  have hM := EF.refl unitModel q emptyUnit
  have hZ := EF.refl unitModel q (fun _ : Unit => ())
  have hTail := hM.sum hD
  have hRest := hA.sum hTail
  have hAbstract := hZ.sum hRest
  have hPhase := hAbstract.map (phaseModelIso a a) (phaseModelIso b a)
  have hStart := hPhase.reindex
    ({ toFun := abstractStartIndex
       invFun := fun x => by
         rcases x with x | x
         · exact ()
         · exact Empty.elim (by
             rcases x with x | x
             · exact x
             · rcases x with x | x <;> exact x)
       left_inv := by intro x; cases x; rfl
       right_inv := by
         intro x
         rcases x with x | x
         · cases x; rfl
         · exact Empty.elim (by
             rcases x with x | x
             · exact x
             · rcases x with x | x <;> exact x) } :
      Unit ≃ Sum Unit (Sum Empty (Sum Empty Empty)))
  refine ⟨a, b, by dsimp [a]; omega, hab, ?_⟩
  convert hStart using 1 <;> ext i <;> cases i <;> rfl

end
end Temporal.TPTLPhaseEF
