module

public import TPTL.ValidQueues

/-!
# Maximum-latency separation for every positive real bound

Refining the common period preserves rational clock comparisons, so the
period of the countermodels can be chosen below any positive bound.
-/

@[expose] public section

namespace Temporal.TPTLMaxLatency

open Temporal TwoBlockTime

noncomputable section

variable {AP Clock : Type*}

/-- A common period below any positive real bound. -/
theorem exists_formula_grid_le (φ : TPTL AP Clock)
    (hnonneg : NonnegativeConstants φ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℝ, 0 < T ∧ T ≤ δ ∧
      TPTLTimedLift.GridAligned T (MetricVocabulary φ) := by
  obtain ⟨T₀, hT₀, _, hgrid⟩ := exists_formula_grid φ hnonneg
  obtain ⟨N, hN⟩ := exists_nat_gt (T₀ / δ)
  have hNpos : (0 : ℝ) < N := lt_trans (div_pos hT₀ hδ) hN
  let T : ℝ := T₀ / N
  have hT : 0 < T := div_pos hT₀ hNpos
  have hTle : T ≤ δ := by
    change T₀ / (N : ℝ) ≤ δ
    apply (div_le_iff₀ hNpos).mpr
    have hbound := (div_lt_iff₀ hδ).mp hN
    nlinarith
  refine ⟨T, hT, hTle, ?_⟩
  intro op c hc
  obtain ⟨k, hk⟩ := hgrid op c hc
  refine ⟨k * N, ?_⟩
  rw [hk]
  dsimp [T]
  push_cast
  field_simp [ne_of_gt hNpos]

namespace Latency

open TwoBlockTime.Latency

theorem good_maxLatency_of_le {T δ : ℝ} (hT : 0 < T) (hTle : T ≤ δ)
    {N : ℕ} (hN : 0 < N) : RankMaxLatency T hT N N hN hN δ := by
  intro n
  change Point.stamp T (departurePoint N N n hN) ≤
    Point.stamp T (arrivalPoint N N n hN) + δ
  simp only [Point.stamp, Point.normalized, departurePoint, arrivalPoint,
    Phase.coord, DenseBlock.Point.coord]
  nlinarith

theorem bad_not_maxLatency_of_lt {T δ : ℝ} (hT : 0 < T)
    {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    ¬ RankMaxLatency T hT b a (by omega) ha δ := by
  obtain ⟨M, hM⟩ := exists_nat_gt (δ / T + 1)
  let n := a * b * M
  intro hmax
  have h := hmax n
  change Point.stamp T (departurePoint b a n ha) ≤
    Point.stamp T (arrivalPoint b a n (by omega)) + δ at h
  have hdepPhase : 0 < Phase.coord (departurePoint b a n ha).phase := by
    simp [departurePoint, Phase.coord, DenseBlock.Point.coord]
    positivity
  have harrPhase : Phase.coord (arrivalPoint b a n (by omega)).phase < 1 :=
    Phase.coord_lt_one _
  have hdivD : n / a = b * M := by
    dsimp [n]
    simpa [Nat.mul_assoc] using Nat.mul_div_right (b * M) ha
  have hdivA : n / b = a * M := by
    dsimp [n]
    calc
      a * b * M / b = (a * M) * b / b := by
        congr 1
        ac_rfl
      _ = a * M := Nat.mul_div_left _ (by omega)
  have hdepLower : ((n / a : ℕ) : ℝ) * T <
      Point.stamp T (departurePoint b a n ha) := by
    dsimp [Point.stamp, Point.normalized, departurePoint]
    apply mul_lt_mul_of_pos_right _ hT
    apply lt_add_of_pos_right
    simpa [departurePoint] using hdepPhase
  have harrUpper : Point.stamp T (arrivalPoint b a n (by omega)) <
      (((n / b : ℕ) : ℝ) + 1) * T := by
    dsimp [Point.stamp, Point.normalized, arrivalPoint]
    apply mul_lt_mul_of_pos_right _ hT
    simpa [arrivalPoint, add_comm] using
      add_lt_add_left harrPhase ((n / b : ℕ) : ℝ)
  have hrecip : (δ / T) * T = δ := by field_simp
  have hMR : δ / T + 1 < (M : ℝ) := by exact_mod_cast hM
  have hgap : (a : ℝ) + 1 ≤ b := by exact_mod_cast (show a + 1 ≤ b by omega)
  rw [hdivD] at hdepLower
  rw [hdivA] at harrUpper
  push_cast at hdepLower harrUpper hMR
  have hMT : δ + T < (M : ℝ) * T := by
    have := mul_lt_mul_of_pos_right hMR hT
    nlinarith
  have hgapM : (a : ℝ) * M + M ≤ (b : ℝ) * M := by
    have hM0 : (0 : ℝ) ≤ M := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hgap hM0]
  nlinarith

end Latency
end
end Temporal.TPTLMaxLatency

namespace Temporal.TPTLQueues

open TwoBlockTime TwoBlockTime.Latency

noncomputable section

theorem periodic_indistinguishable_le [DecidableEq Clock]
    (φ : TPTL Phase.QueueAtom Clock) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (T : ℝ) (hT : 0 < T) (a b : ℕ) (_ : 0 < a) (_ : a < b),
      T ≤ δ ∧ (TPTL.Holds (Point.trace T hT a a) φ ↔
        TPTL.Holds (Point.trace T hT b a) φ) := by
  let ψ := TPTLMaxLatency.normalizeConstants φ
  obtain ⟨T, hT, hTle, hgrid⟩ := TPTLMaxLatency.exists_formula_grid_le ψ
    (TPTLMaxLatency.normalizeConstants_nonnegative φ) hδ
  obtain ⟨a, b, ha, hab, hphase⟩ :=
    TPTLPhaseEF.exists_unequal_phase_ef (TPTLFullEF.Rank ψ)
  have htimed := TPTLTimedLift.phaseEF_to_timedEF hT hgrid hphase (fun _ : Unit => 0)
  have hstart : TPTLFullEF.EF (TPTLMaxLatency.MetricVocabulary ψ)
      (Point.trace T hT a a) (Point.trace T hT b a)
      (TPTLFullEF.Rank ψ) TPTLFullEF.initial := by
    convert htimed using 1 <;> ext i <;> cases i <;>
      simp [TPTLTimedLift.timedPosition, TPTLFullEF.initial,
        OrderEF.Position.diagonal, OrderEF.Position.map,
        Point.stamp, Point.normalized, Phase.coord]
  have hsame := TPTLFullEF.preserves_holds ψ
    (TPTLMaxLatency.usesOnly_metricVocabulary ψ) hstart le_rfl
  refine ⟨T, hT, a, b, ha, hab, hTle, ?_⟩
  simpa only [ψ, TPTLMaxLatency.holds_normalizeConstants] using hsame

theorem validQueue_countermodels_of_pos [DecidableEq Clock]
    (φ : TPTL Phase.QueueAtom Clock) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K L : Queue, K.MaxLatency δ ∧ ¬ L.MaxLatency δ ∧
      (TPTL.Holds K.signal φ ↔ TPTL.Holds L.signal φ) := by
  obtain ⟨T, hT, a, b, ha, hab, hTle, hsame⟩ := periodic_indistinguishable_le φ hδ
  let K := periodicQueue T hT a a ha ha le_rfl
  let L := periodicQueue T hT b a (by omega) ha hab.le
  refine ⟨K, L, ?_, ?_, ?_⟩
  · exact TPTLMaxLatency.Latency.good_maxLatency_of_le hT hTle ha
  · exact TPTLMaxLatency.Latency.bad_not_maxLatency_of_lt hT ha hab
  · simpa only [K, L, periodicQueue_signal] using hsame

theorem not_defines_validQueues_of_pos [DecidableEq Clock] {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ φ : TPTL Phase.QueueAtom Clock,
      ∀ Q : Queue, TPTL.Holds Q.signal φ ↔ Q.MaxLatency δ := by
  rintro ⟨φ, hdefines⟩
  obtain ⟨K, L, hK, hL, hsame⟩ := validQueue_countermodels_of_pos φ hδ
  exact hL ((hdefines L).mp (hsame.mp ((hdefines K).mpr hK)))

theorem not_defines_under_tptl_encoding_of_pos
    {AP Clock DefinitionClock : Type*} [DecidableEq Clock] [DecidableEq DefinitionClock]
    (θ : AP → TPTL Phase.QueueAtom DefinitionClock) {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ φ : TPTL AP Clock, ∀ Q : Queue,
      TPTL.Holds (TPTL.definedSignal θ Q.signal) φ ↔ Q.MaxLatency δ := by
  rintro ⟨φ, hdefines⟩
  apply not_defines_validQueues_of_pos (Clock := Sum Clock DefinitionClock) hδ
  refine ⟨TPTL.expandDefinitions θ φ, ?_⟩
  intro Q
  exact (TPTL.holds_expandDefinitions θ Q.signal φ).trans (hdefines Q)

theorem not_defines_validQueues_nonStrict_of_pos [DecidableEq Clock] {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ φ : TPTL Phase.QueueAtom Clock,
      ∀ Q : Queue, TPTL.NonStrictHolds Q.signal φ ↔ Q.MaxLatency δ := by
  rintro ⟨φ, hdefines⟩
  apply not_defines_validQueues_of_pos (Clock := Clock) hδ
  refine ⟨TPTL.nonStrictToStrict φ, ?_⟩
  intro Q
  exact (TPTL.holds_nonStrictToStrict Q.signal φ).trans (hdefines Q)

theorem not_defines_under_nonStrict_tptl_encoding_of_pos
    {AP Clock DefinitionClock : Type*} [DecidableEq Clock] [DecidableEq DefinitionClock]
    (θ : AP → TPTL Phase.QueueAtom DefinitionClock) {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ φ : TPTL AP Clock, ∀ Q : Queue,
      TPTL.NonStrictHolds (TPTL.nonStrictDefinedSignal θ Q.signal) φ ↔ Q.MaxLatency δ := by
  rintro ⟨φ, hdefines⟩
  apply not_defines_under_tptl_encoding_of_pos (Clock := Clock)
    (fun p => TPTL.nonStrictToStrict (θ p)) hδ
  refine ⟨TPTL.nonStrictToStrict φ, ?_⟩
  intro Q
  rw [← TPTL.nonStrictDefinedSignal_eq]
  exact (TPTL.holds_nonStrictToStrict _ φ).trans (hdefines Q)

end
end Temporal.TPTLQueues
