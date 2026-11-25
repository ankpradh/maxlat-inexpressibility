module

public import TPTL.TimedLift
public import TPTL.Latency

/-!
# Maximum latency is not definable in continuous-time TPTL
-/

@[expose] public section

namespace Temporal.TPTLMaxLatency

open Temporal TwoBlockTime

noncomputable section

def MetricVocabulary (φ : TPTL AP Clock) (op : ClockCmp) (c : ℚ) : Prop :=
  ∃ x, (x, op, c) ∈ ClockVocabulary.FormulaClockAtoms φ

def FormulaClockConstants (φ : TPTL AP Clock) : List ℚ :=
  (ClockVocabulary.FormulaClockAtoms φ).map fun a => a.2.2

def NonnegativeConstants (φ : TPTL AP Clock) : Prop :=
  ∀ c ∈ FormulaClockConstants φ, 0 ≤ c

theorem usesOnly_metricVocabulary (φ : TPTL AP Clock) :
    TPTLFullEF.UsesOnly (MetricVocabulary φ) φ := by
  induction φ with
  | atom => trivial
  | clock x op c => exact ⟨x, by simp [MetricVocabulary, ClockVocabulary.FormulaClockAtoms]⟩
  | neg φ ih => exact ih
  | reset x φ ih => exact ih
  | and φ ψ ihφ ihψ =>
      constructor
      · exact TPTLFullEF.UsesOnly.mono ihφ (by
          intro op c ⟨x, hx⟩
          exact ⟨x, by simp [MetricVocabulary, ClockVocabulary.FormulaClockAtoms, hx]⟩)
      · exact TPTLFullEF.UsesOnly.mono ihψ (by
          intro op c ⟨x, hx⟩
          exact ⟨x, by simp [MetricVocabulary, ClockVocabulary.FormulaClockAtoms, hx]⟩)
  | «until» φ ψ ihφ ihψ =>
      constructor
      · exact TPTLFullEF.UsesOnly.mono ihφ (by
          intro op c ⟨x, hx⟩
          exact ⟨x, by simp [MetricVocabulary, ClockVocabulary.FormulaClockAtoms, hx]⟩)
      · exact TPTLFullEF.UsesOnly.mono ihψ (by
          intro op c ⟨x, hx⟩
          exact ⟨x, by simp [MetricVocabulary, ClockVocabulary.FormulaClockAtoms, hx]⟩)

theorem metric_constant_mem (φ : TPTL AP Clock)
    {op : ClockCmp} {c : ℚ} (h : MetricVocabulary φ op c) :
    c ∈ FormulaClockConstants φ := by
  obtain ⟨x, hx⟩ := h
  exact List.mem_map.mpr ⟨(x, op, c), hx, rfl⟩

theorem exists_formula_grid (φ : TPTL AP Clock)
    (hnonneg : NonnegativeConstants φ) :
    ∃ T : ℝ, 0 < T ∧ T ≤ 1 ∧
      TPTLTimedLift.GridAligned T (MetricVocabulary φ) := by
  obtain ⟨D, hD, hden⟩ := RationalGrid.list_common_denominator
    (FormulaClockConstants φ) hnonneg
  let T : ℝ := 1 / D
  have hT : 0 < T := by dsimp [T]; positivity
  have hTle : T ≤ 1 := by
    dsimp [T]
    rw [div_le_one (by positivity : (0 : ℝ) < D)]
    exact_mod_cast hD
  refine ⟨T, hT, hTle, ?_⟩
  intro op c hc
  obtain ⟨k, hk⟩ := hden c (metric_constant_mem φ hc)
  refine ⟨k, ?_⟩
  rw [hk]
  dsimp [T]
  field_simp

namespace Latency

open TwoBlockTime.Latency

theorem bad_not_maxLatency_one_of_lt {T : ℝ} (hT : 0 < T)
    {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    ¬ RankMaxLatency T hT b a (by omega) ha 1 := by
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / T + 1)
  let n := a * b * M
  intro hmax
  have h := hmax n
  change Point.stamp T (departurePoint b a n ha) ≤
    Point.stamp T (arrivalPoint b a n (by omega)) + 1 at h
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
  have hrecip : (1 / T) * T = 1 := by field_simp
  have hMR : 1 / T + 1 < (M : ℝ) := by exact_mod_cast hM
  have hgap : (a : ℝ) + 1 ≤ b := by exact_mod_cast (show a + 1 ≤ b by omega)
  rw [hdivD] at hdepLower
  rw [hdivA] at harrUpper
  push_cast at hdepLower harrUpper hMR
  have hMT : 1 + T < (M : ℝ) * T := by
    have := mul_lt_mul_of_pos_right hMR hT
    nlinarith
  have hgapM : (a : ℝ) * M + M ≤ (b : ℝ) * M := by
    have hM0 : (0 : ℝ) ≤ M := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hgap hM0]
  nlinarith

end Latency

def DefinesRankMaxLatencyOne [DecidableEq Clock]
    (φ : TPTL Phase.QueueAtom Clock) : Prop :=
  ∀ (T : ℝ) (hT : 0 < T) (a d : ℕ) (ha : 0 < a) (hd : 0 < d),
    TPTL.Holds (Point.trace T hT a d) φ ↔
      Latency.RankMaxLatency T hT a d ha hd 1

/-- No continuous-time TPTL formula with nonnegative clock constants defines
rank-matched maximum latency of one. -/
theorem maxLatency_not_definable_by_continuous_tptl_nonnegative
    [DecidableEq Clock] :
    ¬ ∃ φ : TPTL Phase.QueueAtom Clock,
      NonnegativeConstants φ ∧ DefinesRankMaxLatencyOne φ := by
  rintro ⟨φ, hnonneg, hdefines⟩
  obtain ⟨T, hT, hTle, hgrid⟩ := exists_formula_grid φ hnonneg
  obtain ⟨a, b, ha, hab, hphase⟩ :=
    TPTLPhaseEF.exists_unequal_phase_ef (TPTLFullEF.Rank φ)
  have htimed := TPTLTimedLift.phaseEF_to_timedEF hT hgrid hphase
    (fun _ : Unit => 0)
  have hstart : TPTLFullEF.EF (MetricVocabulary φ)
      (Point.trace T hT a a) (Point.trace T hT b a)
      (TPTLFullEF.Rank φ) TPTLFullEF.initial := by
    convert htimed using 1 <;> ext i <;> cases i <;>
      simp [TPTLTimedLift.timedPosition, TPTLFullEF.initial,
        OrderEF.Position.diagonal, OrderEF.Position.map,
        Point.stamp, Point.normalized, Phase.coord]
  have hequiv : TPTL.Holds (Point.trace T hT a a) φ ↔
      TPTL.Holds (Point.trace T hT b a) φ :=
    TPTLFullEF.preserves_holds φ (usesOnly_metricVocabulary φ) hstart le_rfl
  have hgood : TPTL.Holds (Point.trace T hT a a) φ :=
    (hdefines T hT a a ha ha).mpr
      (Latency.good_maxLatency_one hT hTle ha)
  have hbad : TPTL.Holds (Point.trace T hT b a) φ := hequiv.mp hgood
  exact Latency.bad_not_maxLatency_one_of_lt hT ha hab
    ((hdefines T hT b a (by omega) ha).mp hbad)

/-- Replace a negative clock test by a constant test on a nonnegative elapsed
time.  Strict comparison with zero is always false; non-strict lower
comparison with zero is always true. -/
def normalizeConstants : TPTL AP Clock → TPTL AP Clock
  | .atom p => .atom p
  | .and φ ψ => .and (normalizeConstants φ) (normalizeConstants ψ)
  | .neg φ => .neg (normalizeConstants φ)
  | .until φ ψ => .until (normalizeConstants φ) (normalizeConstants ψ)
  | .reset x φ => .reset x (normalizeConstants φ)
  | .clock x op c =>
      if 0 ≤ c then .clock x op c
      else match op with
        | .le | .lt | .eq => .clock x .lt 0
        | .gt | .ge => .clock x .ge 0

theorem normalizeConstants_rank (φ : TPTL AP Clock) :
    TPTLFullEF.Rank (normalizeConstants φ) = TPTLFullEF.Rank φ := by
  induction φ with
  | atom => rfl
  | and φ ψ ihφ ihψ => simp [normalizeConstants, TPTLFullEF.Rank, ihφ, ihψ]
  | neg φ ih => simp [normalizeConstants, TPTLFullEF.Rank, ih]
  | «until» φ ψ ihφ ihψ =>
      simp [normalizeConstants, TPTLFullEF.Rank, ihφ, ihψ]
  | reset x φ ih => simp [normalizeConstants, TPTLFullEF.Rank, ih]
  | clock x op c =>
      by_cases hc : 0 ≤ c <;> cases op <;>
        simp [normalizeConstants, TPTLFullEF.Rank, hc]

theorem normalizeConstants_nonnegative (φ : TPTL AP Clock) :
    NonnegativeConstants (normalizeConstants φ) := by
  induction φ with
  | atom => simp [NonnegativeConstants, FormulaClockConstants,
      normalizeConstants, ClockVocabulary.FormulaClockAtoms]
  | and φ ψ ihφ ihψ =>
      simp only [NonnegativeConstants, FormulaClockConstants,
        normalizeConstants, ClockVocabulary.FormulaClockAtoms, List.map_append,
        List.mem_append] at ihφ ihψ ⊢
      intro c hc
      rcases hc with hc | hc
      · exact ihφ c hc
      · exact ihψ c hc
  | neg φ ih => simpa [NonnegativeConstants, FormulaClockConstants,
      normalizeConstants, ClockVocabulary.FormulaClockAtoms] using ih
  | «until» φ ψ ihφ ihψ =>
      simp only [NonnegativeConstants, FormulaClockConstants,
        normalizeConstants, ClockVocabulary.FormulaClockAtoms, List.map_append,
        List.mem_append] at ihφ ihψ ⊢
      intro c hc
      rcases hc with hc | hc
      · exact ihφ c hc
      · exact ihψ c hc
  | reset x φ ih => simpa [NonnegativeConstants, FormulaClockConstants,
      normalizeConstants, ClockVocabulary.FormulaClockAtoms] using ih
  | clock x op c =>
      by_cases hc : 0 ≤ c <;> cases op <;>
        simp [NonnegativeConstants, FormulaClockConstants,
          normalizeConstants, ClockVocabulary.FormulaClockAtoms, hc]

def PastValuation (t : Time) (v : TPTL.Valuation Clock) : Prop :=
  ∀ x, v x ≤ (t : ℝ)

theorem sat_normalizeConstants [DecidableEq Clock]
    (κ : Trace AP) (φ : TPTL AP Clock) {t : Time}
    {v : TPTL.Valuation Clock} (hpast : PastValuation t v) :
    TPTL.Sat κ t v (normalizeConstants φ) ↔ TPTL.Sat κ t v φ := by
  induction φ generalizing t v with
  | atom => rfl
  | and φ ψ ihφ ihψ =>
      exact and_congr (ihφ hpast) (ihψ hpast)
  | neg φ ih => exact not_congr (ih hpast)
  | reset x φ ih =>
      apply ih
      intro y
      by_cases hy : y = x
      · subst y
        simp
      · simp [Function.update, hy]
        exact hpast y
  | clock x op c =>
      have helapsed : 0 ≤ (t : ℝ) - v x := sub_nonneg.mpr (hpast x)
      by_cases hc : 0 ≤ c
      · cases op <;> simp [normalizeConstants, hc, ClockCmp.Holds]
      · have hcR : (c : ℝ) < 0 := by
          exact_mod_cast (lt_of_not_ge hc)
        cases op with
        | le =>
            simp only [normalizeConstants, hc, ite_false, TPTL.Sat,
              ClockCmp.Holds]
            constructor <;> intro h <;> norm_num at h ⊢ <;> linarith
        | lt =>
            simp only [normalizeConstants, hc, ite_false, TPTL.Sat,
              ClockCmp.Holds]
            constructor <;> intro h <;> norm_num at h ⊢ <;> linarith
        | eq =>
            simp only [normalizeConstants, hc, ite_false, TPTL.Sat,
              ClockCmp.Holds]
            constructor <;> intro h <;> norm_num at h ⊢ <;> linarith
        | gt =>
            simp only [normalizeConstants, hc, ite_false, TPTL.Sat,
              ClockCmp.Holds]
            constructor
            · intro _; linarith
            · intro _; simpa using helapsed
        | ge =>
            simp only [normalizeConstants, hc, ite_false, TPTL.Sat,
              ClockCmp.Holds]
            constructor
            · intro _; linarith
            · intro _; simpa using helapsed
  | «until» φ ψ ihφ ihψ =>
      simp only [normalizeConstants, TPTL.Sat]
      constructor
      · rintro ⟨u, htu, hψ, hmiddle⟩
        have hpastU : PastValuation u v := by
          intro x
          exact (hpast x).trans (le_of_lt htu)
        refine ⟨u, htu, (ihψ hpastU).mp hψ, ?_⟩
        intro z htz hzu
        have hpastZ : PastValuation z v := by
          intro x
          exact (hpast x).trans (le_of_lt htz)
        exact (ihφ hpastZ).mp (hmiddle z htz hzu)
      · rintro ⟨u, htu, hψ, hmiddle⟩
        have hpastU : PastValuation u v := by
          intro x
          exact (hpast x).trans (le_of_lt htu)
        refine ⟨u, htu, (ihψ hpastU).mpr hψ, ?_⟩
        intro z htz hzu
        have hpastZ : PastValuation z v := by
          intro x
          exact (hpast x).trans (le_of_lt htz)
        exact (ihφ hpastZ).mpr (hmiddle z htz hzu)

theorem holds_normalizeConstants [DecidableEq Clock]
    (κ : Trace AP) (φ : TPTL AP Clock) :
    TPTL.Holds κ (normalizeConstants φ) ↔ TPTL.Holds κ φ := by
  apply sat_normalizeConstants
  intro x
  rfl

/-- The result also covers the rational-constant syntax of `Semantics.lean`.
Negative tests add no expressive power because elapsed clock values are
nonnegative. -/
theorem maxLatency_not_definable_by_continuous_tptl
    [DecidableEq Clock] :
    ¬ ∃ φ : TPTL Phase.QueueAtom Clock, DefinesRankMaxLatencyOne φ := by
  rintro ⟨φ, hdefines⟩
  apply maxLatency_not_definable_by_continuous_tptl_nonnegative (Clock := Clock)
  refine ⟨normalizeConstants φ, normalizeConstants_nonnegative φ, ?_⟩
  intro T hT a d ha hd
  rw [holds_normalizeConstants]
  exact hdefines T hT a d ha hd

end
end Temporal.TPTLMaxLatency
