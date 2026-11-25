module

public import LHA.Core.PolyhedralInvariants

/-!
# Continuous segments with arbitrary linear invariants

The imported automaton syntax allows every finite Boolean combination of
linear comparisons as an invariant. This file does not assume that an
invariant is convex. It encodes a segment by its duration and coordinate
changes, while checking the invariant throughout the segment.

The maximum-latency separation for this larger class is not asserted here.
-/

@[expose] public section

namespace LHA.General

open LHA.Core

noncomputable section

def advanceByChange (v z : LHValuation Var) (u : ℝ) : LHValuation Var :=
  fun x => v x + u * z x

def InvariantAlongChange [Fintype Var]
    (p : LinearConstraint Var) (v z : LHValuation Var) : Prop :=
  ∀ u : ℝ, 0 ≤ u → u ≤ 1 → p.eval (advanceByChange v z u)

/-- The coordinate change `z` over duration `d` respects the rate bounds,
and the invariant holds at every point of the segment, including when the
duration is zero. -/
def ChangeFeasible [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (q : Loc) (v : LHValuation Var) (d : ℝ) (z : LHValuation Var) : Prop :=
  0 ≤ d ∧
  (∀ x, A.lowerRate q x * d ≤ z x ∧ z x ≤ A.upperRate q x * d) ∧
  InvariantAlongChange (A.invariant q) v z

theorem advanceByChange_rate (v slope : LHValuation Var) (d u : ℝ) :
    advanceByChange v (fun x => slope x * d) u =
      advanceAtSlope v slope (u * d) := by
  funext x
  simp only [advanceByChange, advanceAtSlope]
  ring

theorem continuous_to_changeFeasible [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    {q : Loc} {v slope : LHValuation Var} {d : ℝ}
    (h : LHAContinuous A q v d slope) :
    ChangeFeasible A q v d (fun x => slope x * d) := by
  rcases h with ⟨hd, hr, hi⟩
  refine ⟨hd, ?_, ?_⟩
  · intro x
    exact ⟨mul_le_mul_of_nonneg_right (hr x).1 hd,
      mul_le_mul_of_nonneg_right (hr x).2 hd⟩
  · intro u hu0 hu1
    rw [advanceByChange_rate]
    apply hi (u * d) (mul_nonneg hu0 hd)
    nlinarith

theorem changeFeasible_to_continuous [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    {q : Loc} {v z : LHValuation Var} {d : ℝ}
    (h : ChangeFeasible A q v d z) :
    ∃ slope : LHValuation Var,
      LHAContinuous A q v d slope ∧ (∀ x, z x = slope x * d) := by
  rcases h with ⟨hd, hr, hi⟩
  by_cases hz : d = 0
  · have hchange : z = 0 := by
      funext x
      have hx := hr x
      simp only [hz, mul_zero] at hx
      exact le_antisymm hx.2 hx.1
    refine ⟨A.lowerRate q, ⟨hd, ?_, ?_⟩, ?_⟩
    · intro x
      exact ⟨le_rfl, A.rateBounds q x⟩
    · intro u hu0 hud
      have hu : u = 0 := le_antisymm (hz ▸ hud) hu0
      have hv := hi 0 le_rfl zero_le_one
      have heq : advanceByChange v z 0 =
          advanceAtSlope v (A.lowerRate q) u := by
        funext x
        simp [advanceByChange, advanceAtSlope, hu]
      rwa [heq] at hv
    · intro x
      simp [hchange, hz]
  · have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hz)
    refine ⟨fun x => z x / d, ⟨hd, ?_, ?_⟩, ?_⟩
    · intro x
      exact ⟨(le_div_iff₀ hdpos).mpr (hr x).1,
        (div_le_iff₀ hdpos).mpr (hr x).2⟩
    · intro u hu0 hud
      have hn0 : 0 ≤ u / d := div_nonneg hu0 hd
      have hn1 : u / d ≤ 1 := (div_le_iff₀ hdpos).mpr (by simpa using hud)
      have hv := hi (u / d) hn0 hn1
      have heq : advanceByChange v z (u / d) =
          advanceAtSlope v (fun x => z x / d) u := by
        funext x
        simp only [advanceByChange, advanceAtSlope]
        ring
      rwa [heq] at hv
    · intro x
      exact (div_mul_cancel₀ (z x) hz).symm

theorem changeFeasible_iff_exists_segment [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (q : Loc) (v : LHValuation Var) (d : ℝ) (z : LHValuation Var) :
    ChangeFeasible A q v d z ↔
      ∃ slope : LHValuation Var,
        LHAContinuous A q v d slope ∧ (∀ x, z x = slope x * d) := by
  constructor
  · exact changeFeasible_to_continuous A
  · rintro ⟨slope, hc, hz⟩
    have heq : z = fun x => slope x * d := funext hz
    rw [heq]
    exact continuous_to_changeFeasible A hc

/-- Checking only the endpoints fails for a permitted nonconvex invariant. -/
theorem nonconvex_endpoints_do_not_suffice :
    ∃ p : LinearConstraint (Fin 1),
      p.eval (fun _ => 0) ∧ p.eval (fun _ => 2) ∧
        ¬ InvariantAlongChange p (fun _ => 0) (fun _ => 2) := by
  let e : LinearExpression (Fin 1) := ⟨fun _ => 1⟩
  let p : LinearConstraint (Fin 1) := .or (.not (.gt e 0)) (.not (.lt e 2))
  refine ⟨p, ?_, ?_, ?_⟩
  · norm_num [p, e, LinearConstraint.eval, LinearExpression.eval]
  · norm_num [p, e, LinearConstraint.eval, LinearExpression.eval]
  · intro h
    have hm := h (1 / 2) (by norm_num) (by norm_num)
    norm_num [p, e, LinearConstraint.eval, LinearExpression.eval,
      advanceByChange] at hm

end

end LHA.General
