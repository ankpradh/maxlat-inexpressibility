module

public import LHA.General.CLRuns
public import LHA.Core.LHATimeScaling

/-! # Observed-time scaling with full continuous/discrete run semantics -/

@[expose] public section

namespace LHA.General

open LHA.Core

noncomputable section

private theorem continuous_scale [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId) (c : ℝ) (hc : 0 < c)
    {q v duration slope} (h : LHAContinuous A q v duration slope) :
    LHAContinuous (timeScaledLHA A c hc) q v (c * duration)
      (fun x => slope x / c) := by
  refine ⟨mul_nonneg hc.le h.1, ?_, ?_⟩
  · intro x
    exact ⟨(div_le_div_iff_of_pos_right hc).mpr (h.2.1 x).1,
      (div_le_div_iff_of_pos_right hc).mpr (h.2.1 x).2⟩
  · intro u hu0 huD
    have hu : u / c ≤ duration := (div_le_iff₀ hc).mpr (by nlinarith)
    have hpoint : advanceAtSlope v (fun x => slope x / c) u =
        advanceAtSlope v slope (u / c) := by
      funext x
      dsimp [advanceAtSlope]
      ring
    change (A.invariant q).eval _
    rw [hpoint]
    exact h.2.2 _ (div_nonneg hu0 hc.le) hu

private theorem continuous_unscale [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId) (c : ℝ) (hc : 0 < c)
    {q v duration slope}
    (h : LHAContinuous (timeScaledLHA A c hc) q v duration slope) :
    LHAContinuous A q v (duration / c) (fun x => c * slope x) := by
  refine ⟨div_nonneg h.1 hc.le, ?_, ?_⟩
  · intro x
    have hl := (div_le_iff₀ hc).mp (h.2.1 x).1
    have hu := (le_div_iff₀ hc).mp (h.2.1 x).2
    constructor <;> nlinarith
  · intro u hu0 huD
    have hu : c * u ≤ duration := by
      have := (le_div_iff₀ hc).mp huD
      nlinarith
    have hpoint : advanceAtSlope v (fun x => c * slope x) u =
        advanceAtSlope v slope (c * u) := by
      funext x
      dsimp [advanceAtSlope]
      ring
    rw [hpoint]
    exact h.2.2 _ (mul_nonneg hc.le hu0) hu

theorem CLObservedRuns.scale [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId) (c : ℝ) (hc : 0 < c)
    (h : CLObservedRuns A cfg t w cfg' t') :
    CLObservedRuns (timeScaledLHA A c hc) cfg (c * t)
      (scaleAbsoluteWord c w) cfg' (c * t') := by
  induction h with
  | nil => exact .nil _ _
  | @flow cfg cfg' t t' w duration slope hf hrun ih =>
      have hd : observedDelay (timeScaledLHA A c hc) cfg.location (c * duration) =
          c * observedDelay A cfg.location duration := by
        change (if A.observable cfg.location then c * duration else 0) =
          c * (if A.observable cfg.location then duration else 0)
        split <;> simp
      have ih' := ih
      rw [mul_add, ← hd] at ih'
      have hr := CLObservedRuns.flow (c * duration) (fun x => slope x / c)
        (continuous_scale A c hc hf) (by
          simpa only [advance_scaledSlope_scaledDuration _ _ _ _ hc.ne'] using ih')
      exact hr
  | silent e he hl hrun ih => exact .silent e he hl ih
  | visible e he hl hrun ih =>
      simpa only [scaleAbsoluteWord, List.map_cons] using
        (CLObservedRuns.visible (A := timeScaledLHA A c hc) e he hl ih)

theorem CLObservedRuns.unscale [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId) (c : ℝ) (hc : 0 < c)
    (h : CLObservedRuns (timeScaledLHA A c hc) cfg t w cfg' t') :
    CLObservedRuns A cfg (t / c) (unscaleAbsoluteWord c w) cfg' (t' / c) := by
  induction h with
  | nil => exact .nil _ _
  | @flow cfg cfg' t t' w duration slope hf hrun ih =>
      have hd : observedDelay A cfg.location (duration / c) =
          observedDelay (timeScaledLHA A c hc) cfg.location duration / c := by
        change (if A.observable cfg.location then duration / c else 0) =
          (if A.observable cfg.location then duration else 0) / c
        split <;> simp
      have ih' := ih
      rw [add_div, ← hd] at ih'
      exact CLObservedRuns.flow (duration / c) (fun x => c * slope x)
        (continuous_unscale A c hc hf) (by
          simpa only [advance_unscaledSlope_unscaledDuration _ _ _ _ hc.ne'] using ih')
  | silent e he hl hrun ih => exact .silent e he hl ih
  | visible e he hl hrun ih =>
      simpa only [unscaleAbsoluteWord, List.map_cons] using
        (CLObservedRuns.visible (A := A) e he hl ih)

theorem CLAcceptsObserved_scale_iff [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (c : ℝ) (hc : 0 < c) (w : AbsoluteTimedWord Label) :
    CLAcceptsObserved (timeScaledLHA A c hc) (scaleAbsoluteWord c w) ↔
      CLAcceptsObserved A w := by
  constructor
  · rintro ⟨final, tf, hr, ha⟩
    have h := hr.unscale A c hc
    simp only [zero_div, unscale_scaleAbsoluteWord c hc.ne' w] at h
    exact ⟨final, tf / c, h, ha⟩
  · rintro ⟨final, tf, hr, ha⟩
    refine ⟨final, c * tf, ?_, ha⟩
    change CLObservedRuns (timeScaledLHA A c hc)
      ⟨A.initial, lhaZeroValuation⟩ 0 (scaleAbsoluteWord c w) final (c * tf)
    simpa only [mul_zero] using hr.scale A c hc

end
end LHA.General
