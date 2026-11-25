module

public import TPTL.PhaseEF
public import TPTL.FullEF
public import TPTL.RationalGrid
public import TPTL.PeriodicTraces

/-!
# Lifting the phase EF game to continuous time

The two timed structures use the same period number at matched points.  All
metric constants lie on the chosen period grid.  Their comparisons therefore
depend only on the period difference and on the order of the two phases.
-/

@[expose] public section

namespace Temporal.TPTLTimedLift

open Temporal TwoBlockTime

noncomputable section

def labelSet : TPTLPhaseEF.PhaseLabel → Set Phase.QueueAtom
  | .empty => ∅
  | .arrival => {.arrival}
  | .departure => {.departure}

theorem phase_label_set (p : Phase a d) :
    Phase.label p = labelSet ((TPTLPhaseEF.phaseModel a d).label p) := by
  cases p with
  | zero => rfl
  | middle => rfl
  | arrivals p => cases p <;> rfl
  | departures p => cases p <;> rfl

/-- Every relevant clock constant is a nonnegative multiple of `T`. -/
def GridAligned (T : ℝ) (E : ClockCmp → ℚ → Prop) : Prop :=
  ∀ op c, E op c → ∃ k : ℕ, (c : ℝ) = (k : ℝ) * T

def timedPosition (T : ℝ) (hT : 0 < T) (period : ι → ℕ)
    (P : OrderEF.Position ι (Phase a₀ d₀) (Phase a₁ d₁)) :
    TPTLFullEF.Position ι where
  left i := Point.equivTime T hT ⟨period i, P.left i⟩
  right i := Point.equivTime T hT ⟨period i, P.right i⟩

theorem normalized_order_iff
    {p u : Phase a₀ d₀} {s v : Phase a₁ d₁}
    {n m : ℕ} (hpu : Phase.before p u ↔ Phase.before s v) :
    ((n : ℝ) + Phase.coord p < (m : ℝ) + Phase.coord u ↔
      (n : ℝ) + Phase.coord s < (m : ℝ) + Phase.coord v) := by
  rcases lt_trichotomy n m with hnm | hnm | hmn
  · have hcast : (n : ℝ) + 1 ≤ m := by exact_mod_cast (show n + 1 ≤ m by omega)
    constructor <;> intro _ <;>
      nlinarith [Phase.coord_lt_one p, Phase.coord_lt_one s,
        Phase.coord_nonneg u, Phase.coord_nonneg v]
  · subst m
    simp only [add_lt_add_iff_left]
    exact hpu
  · have hcast : (m : ℝ) + 1 ≤ n := by exact_mod_cast (show m + 1 ≤ n by omega)
    constructor <;> intro h <;>
      nlinarith [Phase.coord_lt_one u, Phase.coord_lt_one v,
        Phase.coord_nonneg p, Phase.coord_nonneg s]

theorem phase_eq_iff_of_order
    {p u : Phase a₀ d₀} {s v : Phase a₁ d₁}
    (hforward : Phase.before p u ↔ Phase.before s v)
    (hback : Phase.before u p ↔ Phase.before v s) :
    p = u ↔ s = v := by
  constructor
  · intro h
    subst u
    have hn₁ : ¬ Phase.before s v := fun h =>
      Phase.before_irrefl p (hforward.mpr h)
    have hn₂ : ¬ Phase.before v s := fun h =>
      Phase.before_irrefl p (hback.mpr h)
    by_contra hsv
    rcases Phase.before_total_of_ne hsv with h | h
    · exact hn₁ h
    · exact hn₂ h
  · intro h
    subst v
    have hn₁ : ¬ Phase.before p u := fun h =>
      Phase.before_irrefl s (hforward.mp h)
    have hn₂ : ¬ Phase.before u p := fun h =>
      Phase.before_irrefl s (hback.mp h)
    by_contra hpu
    rcases Phase.before_total_of_ne hpu with h | h
    · exact hn₁ h
    · exact hn₂ h

theorem grid_difference_lt_eq {T : ℝ} (hT : 0 < T)
    {p u : Phase a₀ d₀} {s v : Phase a₁ d₁}
    {n m k : ℕ}
    (hforward : Phase.before p u ↔ Phase.before s v)
    (hback : Phase.before u p ↔ Phase.before v s) :
    (((m : ℝ) + Phase.coord u) * T -
          ((n : ℝ) + Phase.coord p) * T < (k : ℝ) * T ↔
        ((m : ℝ) + Phase.coord v) * T -
          ((n : ℝ) + Phase.coord s) * T < (k : ℝ) * T) ∧
      (((m : ℝ) + Phase.coord u) * T -
          ((n : ℝ) + Phase.coord p) * T = (k : ℝ) * T ↔
        ((m : ℝ) + Phase.coord v) * T -
          ((n : ℝ) + Phase.coord s) * T = (k : ℝ) * T) := by
  by_cases hnm : n ≤ m
  · have hp0 : 0 ≤ Phase.coord p * T := mul_nonneg (Phase.coord_nonneg p) hT.le
    have hu0 : 0 ≤ Phase.coord u * T := mul_nonneg (Phase.coord_nonneg u) hT.le
    have hs0 : 0 ≤ Phase.coord s * T := mul_nonneg (Phase.coord_nonneg s) hT.le
    have hv0 : 0 ≤ Phase.coord v * T := mul_nonneg (Phase.coord_nonneg v) hT.le
    have hpT : Phase.coord p * T < T := by nlinarith [Phase.coord_lt_one p]
    have huT : Phase.coord u * T < T := by nlinarith [Phase.coord_lt_one u]
    have hsT : Phase.coord s * T < T := by nlinarith [Phase.coord_lt_one s]
    have hvT : Phase.coord v * T < T := by nlinarith [Phase.coord_lt_one v]
    have hbackT : Phase.coord u * T < Phase.coord p * T ↔
        Phase.coord v * T < Phase.coord s * T := by
      constructor
      · intro h
        have hup : Phase.coord u < Phase.coord p := by nlinarith
        exact mul_lt_mul_of_pos_right (hback.mp hup) hT
      · intro h
        have hvs : Phase.coord v < Phase.coord s := by nlinarith
        exact mul_lt_mul_of_pos_right (hback.mpr hvs) hT
    have hlt := RationalGrid.grid_delay_lt_iff hT
      hp0 hpT hu0 huT hs0 hsT hv0 hvT
      hnm hbackT (k := k)
    have heqPhase : Phase.coord p = Phase.coord u ↔
        Phase.coord s = Phase.coord v := by
      simpa only [Phase.coord_injective.eq_iff] using
        phase_eq_iff_of_order hforward hback
    have heqPhaseT : Phase.coord p * T = Phase.coord u * T ↔
        Phase.coord s * T = Phase.coord v * T := by
      constructor
      · intro h
        have hpu : Phase.coord p = Phase.coord u := by nlinarith
        exact congrArg (fun z : ℝ => z * T) (heqPhase.mp hpu)
      · intro h
        have hsv : Phase.coord s = Phase.coord v := by nlinarith
        exact congrArg (fun z : ℝ => z * T) (heqPhase.mpr hsv)
    have heq := RationalGrid.grid_delay_eq_iff hT
      hp0 hpT hu0 huT hs0 hsT hv0 hvT
      hnm heqPhaseT (k := k)
    constructor <;> simpa [mul_add, add_mul] using ‹_›
  · have hmn : m < n := Nat.lt_of_not_ge hnm
    have hleft : ((m : ℝ) + Phase.coord u) * T <
        ((n : ℝ) + Phase.coord p) * T := by
      apply mul_lt_mul_of_pos_right _ hT
      have hcast : (m : ℝ) + 1 ≤ n := by exact_mod_cast (show m + 1 ≤ n by omega)
      nlinarith [Phase.coord_nonneg p, Phase.coord_lt_one u]
    have hright : ((m : ℝ) + Phase.coord v) * T <
        ((n : ℝ) + Phase.coord s) * T := by
      apply mul_lt_mul_of_pos_right _ hT
      have hcast : (m : ℝ) + 1 ≤ n := by exact_mod_cast (show m + 1 ≤ n by omega)
      nlinarith [Phase.coord_nonneg s, Phase.coord_lt_one v]
    have hk : 0 ≤ (k : ℝ) * T := mul_nonneg (by positivity) hT.le
    constructor
    · constructor <;> intro _ <;> linarith
    · constructor <;> intro h <;> linarith

theorem clockCmp_of_lt_eq {x y : ℝ} {c : ℚ}
    (hlt : x < (c : ℝ) ↔ y < (c : ℝ))
    (heq : x = (c : ℝ) ↔ y = (c : ℝ)) (op : ClockCmp) :
    op.Holds x c ↔ op.Holds y c := by
  cases op with
  | le =>
      simp only [ClockCmp.Holds]
      constructor <;> intro h
      · rcases h.lt_or_eq with h | h
        · exact (hlt.mp h).le
        · exact (heq.mp h).le
      · rcases h.lt_or_eq with h | h
        · exact (hlt.mpr h).le
        · exact (heq.mpr h).le
  | lt => exact hlt
  | eq => exact heq
  | gt =>
      simp only [ClockCmp.Holds]
      constructor <;> intro h
      · have hxnot : ¬x < (c : ℝ) := not_lt_of_ge h.le
        have hxne : x ≠ (c : ℝ) := ne_of_gt h
        have hynot : ¬y < (c : ℝ) := fun hy => hxnot (hlt.mpr hy)
        have hyne : y ≠ (c : ℝ) := fun hy => hxne (heq.mpr hy)
        exact lt_of_le_of_ne (le_of_not_gt hynot) (Ne.symm hyne)
      · have hynot : ¬y < (c : ℝ) := not_lt_of_ge h.le
        have hyne : y ≠ (c : ℝ) := ne_of_gt h
        have hxnot : ¬x < (c : ℝ) := fun hx => hynot (hlt.mp hx)
        have hxne : x ≠ (c : ℝ) := fun hx => hyne (heq.mp hx)
        exact lt_of_le_of_ne (le_of_not_gt hxnot) (Ne.symm hxne)
  | ge =>
      simp only [ClockCmp.Holds]
      constructor <;> intro h
      · by_contra hy
        exact (not_lt_of_ge h) (hlt.mpr (lt_of_not_ge hy))
      · by_contra hx
        exact (not_lt_of_ge h) (hlt.mp (lt_of_not_ge hx))

theorem partialIso_to_timed {T : ℝ} (hT : 0 < T)
    {E : ClockCmp → ℚ → Prop} (hgrid : GridAligned T E)
    {P : OrderEF.Position ι (Phase a₀ d₀) (Phase a₁ d₁)}
    (hphase : OrderEF.PartialIso (TPTLPhaseEF.phaseModel a₀ d₀)
      (TPTLPhaseEF.phaseModel a₁ d₁) P)
    (period : ι → ℕ) :
    TPTLFullEF.PartialIso E (Point.trace T hT a₀ d₀)
      (Point.trace T hT a₁ d₁) (timedPosition T hT period P) := by
  constructor
  · intro i
    change Point.trace T hT a₀ d₀
        (Point.equivTime T hT ⟨period i, P.left i⟩) =
      Point.trace T hT a₁ d₁
        (Point.equivTime T hT ⟨period i, P.right i⟩)
    rw [Point.trace_at_point, Point.trace_at_point,
      Point.label]
    change Phase.label (P.left i) = Phase.label (P.right i)
    rw [phase_label_set, phase_label_set]
    rw [hphase.label i]
  · intro i j
    change Point.equivTime T hT ⟨period i, P.left i⟩ <
        Point.equivTime T hT ⟨period j, P.left j⟩ ↔
      Point.equivTime T hT ⟨period i, P.right i⟩ <
        Point.equivTime T hT ⟨period j, P.right j⟩
    rw [← Point.before_iff_equivTime_lt hT,
      ← Point.before_iff_equivTime_lt hT]
    apply normalized_order_iff
    exact hphase.order i j
  · intro i j op c hc
    obtain ⟨k, hk⟩ := hgrid op c hc
    have hpair := grid_difference_lt_eq hT
      (hphase.order j i) (hphase.order i j)
      (n := period j) (m := period i) (k := k)
    apply clockCmp_of_lt_eq
    · simpa [timedPosition, Point.stamp, Point.normalized, hk] using hpair.1
    · simpa [timedPosition, Point.stamp, Point.normalized, hk] using hpair.2

theorem phaseEF_to_timedEF {T : ℝ} (hT : 0 < T)
    {E : ClockCmp → ℚ → Prop} (hgrid : GridAligned T E)
    {q : ℕ} {P : OrderEF.Position ι (Phase a₀ d₀) (Phase a₁ d₁)}
    (hphase : OrderEF.EF (TPTLPhaseEF.phaseModel a₀ d₀)
      (TPTLPhaseEF.phaseModel a₁ d₁) q P)
    (period : ι → ℕ) :
    TPTLFullEF.EF E (Point.trace T hT a₀ d₀) (Point.trace T hT a₁ d₁) q
      (timedPosition T hT period P) := by
  induction q generalizing ι with
  | zero =>
      exact partialIso_to_timed hT hgrid hphase period
  | succ q ih =>
      refine ⟨partialIso_to_timed hT hgrid hphase.1 period, ?_, ?_⟩
      · intro t
        let p := (Point.equivTime T hT : Point a₀ d₀ ≃ Time).symm t
        obtain ⟨v, hv⟩ := hphase.2.1 p.phase
        let s : Time := Point.equivTime T hT
          (⟨p.period, v⟩ : Point a₁ d₁)
        refine ⟨s, ?_⟩
        let period' : Option ι → ℕ := fun i => Option.elim i p.period period
        have hr := ih hv period'
        have hpEq : Point.equivTime T hT
            (⟨p.period, p.phase⟩ : Point a₀ d₀) = t := by
          change Point.equivTime T hT p = t
          exact Equiv.apply_symm_apply _ _
        convert hr using 1 <;> ext i <;> cases i
        · exact congrArg Subtype.val hpEq.symm
        · rfl
        · rfl
        · rfl
      · intro s
        let p := (Point.equivTime T hT : Point a₁ d₁ ≃ Time).symm s
        obtain ⟨u, hu⟩ := hphase.2.2 p.phase
        let t : Time := Point.equivTime T hT
          (⟨p.period, u⟩ : Point a₀ d₀)
        refine ⟨t, ?_⟩
        let period' : Option ι → ℕ := fun i => Option.elim i p.period period
        have hr := ih hu period'
        have hpEq : Point.equivTime T hT
            (⟨p.period, p.phase⟩ : Point a₁ d₁) = s := by
          change Point.equivTime T hT p = s
          exact Equiv.apply_symm_apply _ _
        convert hr using 1 <;> ext i <;> cases i
        · rfl
        · rfl
        · exact congrArg Subtype.val hpEq.symm
        · rfl

end
end Temporal.TPTLTimedLift
