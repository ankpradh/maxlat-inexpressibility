module

public import LHA.General.NormalizationModel

/-!
# Exact meaning of the transformed automaton's guards

The stored starting values, ending values, and duration clock suffice to
validate a whole continuous piece. The proofs below allow every invariant
in the original Boolean grammar, without a convexity hypothesis.
-/

@[expose] public section

namespace LHA.General

open LHA.Core

noncomputable section

theorem currentExpression_eval (e : LinearExpression (Fin d))
    (w : LHValuation (WorkVar d)) :
    (currentExpression e).eval w = e.eval (currentValuation w) := by
  simp [currentExpression, LinearExpression.eval, currentValuation,
    Fintype.sum_option, Fintype.sum_prod_type]

theorem savedExpression_eval (e : LinearExpression (Fin d))
    (w : LHValuation (WorkVar d)) :
    (savedExpression e).eval w = e.eval (savedValuation w) := by
  simp [savedExpression, LinearExpression.eval, savedValuation,
    Fintype.sum_option, Fintype.sum_prod_type]

theorem endpointExpression_eval (e : LinearExpression (Bool × Fin d))
    (w : LHValuation (WorkVar d)) :
    (endpointExpression e).eval w = e.eval (fun i => w (some i)) := by
  simp [endpointExpression, LinearExpression.eval, Fintype.sum_option]

theorem durationExpression_eval (w : LHValuation (WorkVar d)) :
    (durationExpression : LinearExpression (WorkVar d)).eval w = w none := by
  simp [durationExpression, LinearExpression.eval, Fintype.sum_option]

theorem mapConstraint_eval [Fintype Var] [Fintype Var']
    (lift : LinearExpression Var → LinearExpression Var')
    (p : LinearConstraint Var) (v : LHValuation Var) (w : LHValuation Var')
    (h : ∀ e, (lift e).eval w = e.eval v) :
    (mapConstraint lift p).eval w ↔ p.eval v := by
  induction p <;> simp_all [mapConstraint, LinearConstraint.eval]

theorem currentGuard_eval (p : LinearConstraint (Fin d))
    (w : LHValuation (WorkVar d)) :
    (mapConstraint currentExpression p).eval w ↔ p.eval (currentValuation w) :=
  mapConstraint_eval currentExpression p _ _ (fun e => currentExpression_eval e w)

theorem savedGuard_eval (p : LinearConstraint (Fin d))
    (w : LHValuation (WorkVar d)) :
    (mapConstraint savedExpression p).eval w ↔ p.eval (savedValuation w) :=
  mapConstraint_eval savedExpression p _ _ (fun e => savedExpression_eval e w)

def valuationChange (w : LHValuation (WorkVar d)) : LHValuation (Fin d) :=
  fun x => currentValuation w x - savedValuation w x

theorem work_endpoints_eq (w : LHValuation (WorkVar d)) :
    (fun i : Bool × Fin d => w (some i)) =
      endpointValuation (savedValuation w) (valuationChange w) := by
  funext i
  rcases i with ⟨b, x⟩
  cases b <;> simp [endpointValuation, valuationChange,
    currentValuation, savedValuation]

theorem advance_saved_to_current (w : LHValuation (WorkVar d)) :
    advanceByChange (savedValuation w) (valuationChange w) 1 =
      currentValuation w := by
  funext x
  simp [advanceByChange, valuationChange]

theorem exitGuard_exact
    (A : LinearHybridAutomaton Loc (Fin d) Label EdgeId)
    (piece : PieceIndex A) (w : LHValuation (WorkVar d)) :
    (exitGuard A piece).eval w ↔
      (A.invariant piece.1).eval (currentValuation w) ∧
      (A.invariant piece.1).eval (savedValuation w) ∧
      (w none = 0 ∨ InvariantOnOpenChange (pieceConstraint A piece)
        (savedValuation w) (valuationChange w)) := by
  have hendpoint := mapConstraint_eval endpointExpression
    (openEndpointGuard (pieceConstraint A piece)) (fun i => w (some i)) w
    (fun e => endpointExpression_eval e w)
  rw [work_endpoints_eq] at hendpoint
  simp only [exitGuard, LinearConstraint.eval, currentGuard_eval,
    savedGuard_eval, durationExpression_eval, hendpoint,
    openEndpointGuard_exact (pieceConstraint_polyhedral A piece)]

theorem exitGuard_produces_original_segment
    (A : LinearHybridAutomaton Loc (Fin d) Label EdgeId)
    (piece : PieceIndex A) (w : LHValuation (WorkVar d))
    (hd : 0 ≤ w none)
    (hr : ∀ x, A.lowerRate piece.1 x * w none ≤ valuationChange w x ∧
      valuationChange w x ≤ A.upperRate piece.1 x * w none)
    (hg : (exitGuard A piece).eval w) :
    ∃ slope : LHValuation (Fin d),
      LHAContinuous A piece.1 (savedValuation w) (w none) slope ∧
        currentValuation w = advanceAtSlope (savedValuation w) slope (w none) := by
  obtain ⟨hcurrent, hsaved, hbranch⟩ := (exitGuard_exact A piece w).mp hg
  have hi : InvariantAlongChange (A.invariant piece.1)
      (savedValuation w) (valuationChange w) := by
    rcases hbranch with hzero | hopen
    · have hz : valuationChange w = 0 := by
        funext x
        have hx := hr x
        simp only [hzero, mul_zero] at hx
        exact le_antisymm hx.2 hx.1
      intro u _ _
      have heq : advanceByChange (savedValuation w) (valuationChange w) u =
          savedValuation w := by
        funext x
        simp [advanceByChange, hz]
      rwa [heq]
    · apply boundary_and_open_piece_imply_invariant (pieceConstraint_mem A piece)
        (savedValuation w) (valuationChange w) hsaved
      · rwa [advance_saved_to_current]
      · exact (openEndpointGuard_exact (pieceConstraint_polyhedral A piece) _ _).mpr hopen
  obtain ⟨slope, hc, hchange⟩ :=
    changeFeasible_to_continuous A ⟨hd, hr, hi⟩
  refine ⟨slope, hc, ?_⟩
  funext x
  have hx := hchange x
  dsimp [valuationChange] at hx
  simp only [advanceAtSlope]
  linarith

end

end LHA.General
