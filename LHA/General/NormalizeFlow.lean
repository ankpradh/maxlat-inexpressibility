module

public import LHA.General.NormalizationSteps

/-!
# Forward simulation of an unrestricted continuous transition

The finite guarded subdivision is executed by the concrete invariant-free
automaton. Every subsegment preserves its original rate, and the sum of
observed durations is unchanged.
-/

@[expose] public section

namespace LHA.General

open LHA.Core

noncomputable section

theorem observedRuns_finite_chain [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId) (n : ℕ)
    (cfg : Fin (n + 1) → LHAConfig Loc Var) (time : Fin (n + 1) → ℝ)
    (hstep : ∀ i : Fin n,
      LHAObservedRuns A (cfg i.castSucc) (time i.castSucc) []
        (cfg i.succ) (time i.succ)) :
    LHAObservedRuns A (cfg 0) (time 0) [] (cfg (Fin.last n)) (time (Fin.last n)) := by
  induction n with
  | zero => exact .nil _ _
  | succ n ih =>
      have hp := ih (fun i => cfg i.castSucc) (fun i => time i.castSucc)
        (fun i => hstep i.castSucc)
      exact observedRuns_trans A hp (hstep (Fin.last n))

theorem pieceIndex_of_mem
    (A : LinearHybridAutomaton Loc (Fin d) Label EdgeId) (q : Loc)
    {p : LinearConstraint (Fin d)} (hp : p ∈ linearDNF true (A.invariant q)) :
    ∃ piece : PieceIndex A, piece.1 = q ∧ pieceConstraint A piece = p := by
  obtain ⟨i, hi⟩ := List.get_of_mem hp
  exact ⟨⟨q, i⟩, rfl, hi⟩

theorem normalize_continuous_transition
    (A : LinearHybridAutomaton Loc (Fin d) Label EdgeId)
    (q : Loc) (v slope : LHValuation (Fin d)) (duration : ℝ)
    (hc : LHAContinuous A q v duration slope) (t : ℝ) :
    LHAObservedRuns (normalizedLHA A) (boundaryConfig A q v) t []
      (boundaryConfig A q (advanceAtSlope v slope duration))
      (t + observedDelay A q duration) := by
  have hd := hc.1
  have hr := hc.2.1
  have hv0 : (A.invariant q).eval v := by
    have h := hc.2.2 0 le_rfl hd
    have heq : advanceAtSlope v slope 0 = v := by
      funext x
      simp [advanceAtSlope]
    rwa [heq] at h
  by_cases hzero : duration = 0
  · obtain ⟨p, hp, _⟩ := (linearDNF_eval (A.invariant q) v true).mpr hv0
    obtain ⟨piece, hq, hpiece⟩ := pieceIndex_of_mem A q hp
    have hg : (exitGuard A piece).eval
        (workValuation v (advanceAtSlope v slope duration) duration) := by
      rw [exitGuard_exact]
      have heq : advanceAtSlope v slope duration = v := by
        funext x
        simp [advanceAtSlope, hzero]
      simp only [current_workValuation, saved_workValuation, workValuation]
      exact ⟨by simpa [hq, heq] using hv0,
        by simpa [hq] using hv0, Or.inl hzero⟩
    simpa only [hq] using normalized_single_piece_run A piece v duration hd slope
      (by simpa only [hq] using hr) (by simpa only [hq] using hv0) hg t
  · let z : LHValuation (Fin d) := fun x => slope x * duration
    have hi : InvariantAlongChange (A.invariant q) v z :=
      (continuous_to_changeFeasible A hc).2.2
    obtain ⟨n, hn, ts, hmono, hfirst, hlast, hpieces⟩ :=
      unrestricted_segment_finite_guarded_subdivision (A.invariant q) v z hi
    let values : Fin (n + 1) → LHValuation (Fin d) :=
      fun i => advanceByChange v z (ts i)
    let times : Fin (n + 1) → ℝ :=
      fun i => t + observedDelay A q (duration * ts i)
    have hsteps : ∀ i : Fin n,
        LHAObservedRuns (normalizedLHA A) (boundaryConfig A q (values i.castSucc))
          (times i.castSucc) [] (boundaryConfig A q (values i.succ)) (times i.succ) := by
      intro i
      obtain ⟨p, hp, hpoly, hstart, hend, hguard⟩ := hpieces i
      obtain ⟨piece, hq, hpiece⟩ := pieceIndex_of_mem A q hp
      let dur := (ts i.succ - ts i.castSucc) * duration
      have hdiff : 0 < ts i.succ - ts i.castSucc :=
        sub_pos.mpr (hmono (by simp))
      have hdur : 0 ≤ dur := mul_nonneg hdiff.le hd
      have hendvalue : advanceAtSlope (values i.castSucc) slope dur = values i.succ := by
        funext x
        dsimp [values, advanceByChange, advanceAtSlope, z, dur]
        ring
      have hchange : valuationChange
          (workValuation (values i.castSucc) (values i.succ) dur) =
            fun x => (ts i.succ - ts i.castSucc) * z x := by
        funext x
        dsimp [valuationChange, currentValuation, savedValuation, workValuation,
          values, advanceByChange]
        ring
      have hg : (exitGuard A piece).eval
          (workValuation (values i.castSucc)
            (advanceAtSlope (values i.castSucc) slope dur) dur) := by
        rw [hendvalue, exitGuard_exact]
        refine ⟨?_, ?_, Or.inr ?_⟩
        · simpa only [current_workValuation, hq] using hend
        · simpa only [saved_workValuation, hq] using hstart
        · rw [saved_workValuation, hchange, hpiece]
          exact (openEndpointGuard_exact hpoly _ _).mp hguard
      have hrun := normalized_single_piece_run A piece (values i.castSucc)
        dur hdur slope (by simpa only [hq] using hr)
        (by simpa only [hq] using hstart) hg (times i.castSucc)
      have htime : times i.castSucc + observedDelay A q dur = times i.succ := by
        dsimp [times, observedDelay, dur]
        split <;> ring
      simpa only [hq, hendvalue, htime] using hrun
    have hrun := observedRuns_finite_chain (normalizedLHA A) n
      (fun i => boundaryConfig A q (values i)) times hsteps
    have hstart : values 0 = v := by
      funext x
      simp [values, advanceByChange, hfirst]
    have hend : values (Fin.last n) = advanceAtSlope v slope duration := by
      funext x
      simp [values, advanceByChange, advanceAtSlope, z, hlast]
    have ht0 : times 0 = t := by simp [times, hfirst, observedDelay]
    have ht1 : times (Fin.last n) = t + observedDelay A q duration := by
      simp [times, hlast]
    simpa only [hstart, hend, ht0, ht1] using hrun

end

end LHA.General
