module

public import TPTL.BlockScale

/-!
# A two-block periodic dense order realized by nonnegative real time
-/

@[expose] public section

namespace Temporal.TwoBlockTime

open Temporal DenseBlock
noncomputable section

inductive Phase (a d : ℕ) where
  | zero
  | arrivals (p : DenseBlock.Point a)
  | middle
  | departures (p : DenseBlock.Point d)
  deriving DecidableEq

namespace Phase

def coord : Phase a d → ℝ
  | .zero => 0
  | .arrivals p => DenseBlock.Point.coord p / 2
  | .middle => 1 / 2
  | .departures p => (1 + DenseBlock.Point.coord p) / 2

theorem coord_nonneg (p : Phase a d) : 0 ≤ coord p := by
  cases p with
  | zero => simp [coord]
  | arrivals p => exact (div_pos (DenseBlock.Point.coord_pos p) (by norm_num)).le
  | middle => norm_num [coord]
  | departures p =>
      dsimp [coord]
      nlinarith [DenseBlock.Point.coord_pos p]

theorem coord_lt_one (p : Phase a d) : coord p < 1 := by
  cases p with
  | zero => norm_num [coord]
  | arrivals p =>
      dsimp [coord]
      nlinarith [DenseBlock.Point.coord_lt_one p]
  | middle => norm_num [coord]
  | departures p =>
      dsimp [coord]
      nlinarith [DenseBlock.Point.coord_lt_one p]

theorem arrivals_coord_pos (p : DenseBlock.Point a) :
    0 < coord (.arrivals p : Phase a d) := by
  dsimp [coord]
  positivity [DenseBlock.Point.coord_pos p]

theorem arrivals_coord_lt_middle (p : DenseBlock.Point a) :
    coord (.arrivals p : Phase a d) < coord (.middle : Phase a d) := by
  dsimp [coord]
  nlinarith [DenseBlock.Point.coord_lt_one p]

theorem middle_lt_departures_coord (p : DenseBlock.Point d) :
    coord (.middle : Phase a d) < coord (.departures p : Phase a d) := by
  dsimp [coord]
  nlinarith [DenseBlock.Point.coord_pos p]

theorem departures_coord_lt_one (p : DenseBlock.Point d) :
    coord (.departures p : Phase a d) < 1 := coord_lt_one _

theorem coord_injective : Function.Injective (@coord a d) := by
  intro p q h
  cases p with
  | zero =>
      cases q with
      | zero => rfl
      | arrivals q => exact False.elim (by
          dsimp [coord] at h
          linarith [DenseBlock.Point.coord_pos q])
      | middle => norm_num [coord] at h
      | departures q => exact False.elim (by
          dsimp [coord] at h
          linarith [DenseBlock.Point.coord_pos q])
  | arrivals p =>
      cases q with
      | zero => exact False.elim (by
          dsimp [coord] at h
          linarith [DenseBlock.Point.coord_pos p])
      | arrivals q =>
          congr
          apply DenseBlock.Point.coord_injective
          dsimp [coord] at h
          linarith
      | middle => exact False.elim (by
          dsimp [coord] at h
          nlinarith [DenseBlock.Point.coord_lt_one p])
      | departures q => exact False.elim (by
          dsimp [coord] at h
          nlinarith [DenseBlock.Point.coord_lt_one p,
            DenseBlock.Point.coord_pos q])
  | middle =>
      cases q with
      | zero => norm_num [coord] at h
      | arrivals q => exact False.elim (by
          dsimp [coord] at h
          nlinarith [DenseBlock.Point.coord_lt_one q])
      | middle => rfl
      | departures q => exact False.elim (by
          dsimp [coord] at h
          nlinarith [DenseBlock.Point.coord_pos q])
  | departures p =>
      cases q with
      | zero => exact False.elim (by
          dsimp [coord] at h
          linarith [DenseBlock.Point.coord_pos p])
      | arrivals q => exact False.elim (by
          dsimp [coord] at h
          nlinarith [DenseBlock.Point.coord_pos p,
            DenseBlock.Point.coord_lt_one q])
      | middle => exact False.elim (by
          dsimp [coord] at h
          nlinarith [DenseBlock.Point.coord_pos p])
      | departures q =>
          congr
          apply DenseBlock.Point.coord_injective
          dsimp [coord] at h
          linarith

def before (p q : Phase a d) : Prop := coord p < coord q

theorem before_irrefl (p : Phase a d) : ¬ before p p := lt_irrefl _

theorem before_trans {p q r : Phase a d} :
    before p q → before q r → before p r := lt_trans

theorem before_total_of_ne {p q : Phase a d} (h : p ≠ q) :
    before p q ∨ before q p := by
  exact lt_or_gt_of_ne (fun heq => h (coord_injective heq))

theorem coord_surjective_Ico :
    Function.Surjective (fun p : Phase a d =>
      (⟨coord p, coord_nonneg p, coord_lt_one p⟩ : Set.Ico (0 : ℝ) 1)) := by
  intro y
  by_cases hy0 : (y : ℝ) = 0
  · exact ⟨.zero, Subtype.ext (by simpa [coord] using hy0.symm)⟩
  by_cases hyl : (y : ℝ) < 1 / 2
  · have hz0 : 0 < 2 * (y : ℝ) := by
      have : 0 < (y : ℝ) := lt_of_le_of_ne y.2.1 (Ne.symm hy0)
      linarith
    have hz1 : 2 * (y : ℝ) < 1 := by linarith
    obtain ⟨p, hp⟩ := DenseBlock.Point.coord_surjective_Ioo
      (⟨2 * (y : ℝ), hz0, hz1⟩ : Set.Ioo (0 : ℝ) 1)
    refine ⟨.arrivals p, Subtype.ext ?_⟩
    have hpv := congrArg Subtype.val hp
    dsimp [coord]
    dsimp at hpv
    linarith
  · by_cases hym : (y : ℝ) = 1 / 2
    · exact ⟨.middle, Subtype.ext (by simpa [coord] using hym.symm)⟩
    · have hz0 : 0 < 2 * (y : ℝ) - 1 := by
        have : 1 / 2 < (y : ℝ) := lt_of_le_of_ne (le_of_not_gt hyl) (Ne.symm hym)
        linarith
      have hz1 : 2 * (y : ℝ) - 1 < 1 := by linarith [y.2.2]
      obtain ⟨p, hp⟩ := DenseBlock.Point.coord_surjective_Ioo
        (⟨2 * (y : ℝ) - 1, hz0, hz1⟩ : Set.Ioo (0 : ℝ) 1)
      refine ⟨.departures p, Subtype.ext ?_⟩
      have hpv := congrArg Subtype.val hp
      dsimp [coord]
      dsimp at hpv
      linarith

instance : Nonempty (Phase a d) := ⟨.zero⟩

def equivIco : Phase a d ≃ Set.Ico (0 : ℝ) 1 where
  toFun p := ⟨coord p, coord_nonneg p, coord_lt_one p⟩
  invFun := Function.invFun fun p : Phase a d =>
    (⟨coord p, coord_nonneg p, coord_lt_one p⟩ : Set.Ico (0 : ℝ) 1)
  left_inv := Function.leftInverse_invFun (by
    intro p q h
    apply coord_injective
    exact congrArg Subtype.val h)
  right_inv := Function.rightInverse_invFun coord_surjective_Ico

end Phase

structure Point (a d : ℕ) where
  period : ℕ
  phase : Phase a d
  deriving DecidableEq

namespace Point

def normalized (p : Point a d) : ℝ := p.period + Phase.coord p.phase

def before (p q : Point a d) : Prop := normalized p < normalized q

theorem normalized_nonneg (p : Point a d) : 0 ≤ normalized p := by
  dsimp [normalized]
  positivity [Phase.coord_nonneg p.phase]

theorem normalized_injective : Function.Injective (@normalized a d) := by
  intro p q h
  have hp0 := Phase.coord_nonneg p.phase
  have hq0 := Phase.coord_nonneg q.phase
  have hp1 := Phase.coord_lt_one p.phase
  have hq1 := Phase.coord_lt_one q.phase
  have hperiod : p.period = q.period := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hpq | hqp
    · have hcast : (p.period : ℝ) + 1 ≤ q.period := by exact_mod_cast hpq
      dsimp [normalized] at h
      nlinarith
    · have hcast : (q.period : ℝ) + 1 ≤ p.period := by exact_mod_cast hqp
      dsimp [normalized] at h
      nlinarith
  cases p with
  | mk pn pp =>
      cases q with
      | mk qn qp =>
          simp only at hperiod
          subst qn
          have hphase : pp = qp := by
            apply Phase.coord_injective
            dsimp [normalized] at h
            linarith
          subst qp
          rfl

theorem normalized_surjective_nonneg :
    Function.Surjective (fun p : Point a d =>
      (⟨normalized p, normalized_nonneg p⟩ : Set.Ici (0 : ℝ))) := by
  intro t
  let n : ℕ := ⌊(t : ℝ)⌋₊
  let y : ℝ := (t : ℝ) - n
  have hn : (n : ℝ) ≤ (t : ℝ) := Nat.floor_le t.2
  have htn : (t : ℝ) < (n : ℝ) + 1 := Nat.lt_floor_add_one (t : ℝ)
  have hy0 : 0 ≤ y := by dsimp [y]; linarith
  have hy1 : y < 1 := by dsimp [y]; linarith
  obtain ⟨p, hp⟩ := Phase.coord_surjective_Ico
    (⟨y, hy0, hy1⟩ : Set.Ico (0 : ℝ) 1)
  refine ⟨⟨n, p⟩, Subtype.ext ?_⟩
  have hpv := congrArg Subtype.val hp
  dsimp [normalized]
  dsimp at hpv
  rw [hpv]
  dsimp [y]
  ring

instance : Nonempty (Point a d) := ⟨⟨0, .zero⟩⟩

def equivNonnegative : Point a d ≃ Time where
  toFun p := ⟨normalized p, normalized_nonneg p⟩
  invFun := Function.invFun fun p : Point a d =>
    (⟨normalized p, normalized_nonneg p⟩ : Time)
  left_inv := Function.leftInverse_invFun (by
    intro p q h
    apply normalized_injective
    exact congrArg Subtype.val h)
  right_inv := Function.rightInverse_invFun normalized_surjective_nonneg

@[simp] theorem coe_equivNonnegative (p : Point a d) :
    ((equivNonnegative p : Time) : ℝ) = normalized p := rfl

theorem before_iff_time_lt (p q : Point a d) :
    before p q ↔ equivNonnegative p < equivNonnegative q := Iff.rfl

def stamp (T : ℝ) (p : Point a d) : ℝ := normalized p * T

theorem stamp_nonneg {T : ℝ} (hT : 0 < T) (p : Point a d) :
    0 ≤ stamp T p := mul_nonneg (normalized_nonneg p) hT.le

theorem stamp_injective {T : ℝ} (hT : 0 < T) :
    Function.Injective (@stamp a d T) := by
  intro p q h
  apply normalized_injective
  dsimp [stamp] at h
  nlinarith

theorem stamp_surjective_nonneg {T : ℝ} (hT : 0 < T) :
    Function.Surjective (fun p : Point a d =>
      (⟨stamp T p, stamp_nonneg hT p⟩ : Time)) := by
  intro t
  have hdiv : 0 ≤ (t : ℝ) / T := div_nonneg t.2 hT.le
  obtain ⟨p, hp⟩ := normalized_surjective_nonneg
    (⟨(t : ℝ) / T, hdiv⟩ : Time)
  refine ⟨p, Subtype.ext ?_⟩
  have hpv := congrArg Subtype.val hp
  dsimp at hpv
  dsimp [stamp]
  rw [hpv]
  field_simp

def equivTime (T : ℝ) (hT : 0 < T) : Point a d ≃ Time where
  toFun p := ⟨stamp T p, stamp_nonneg hT p⟩
  invFun := Function.invFun fun p : Point a d =>
    (⟨stamp T p, stamp_nonneg hT p⟩ : Time)
  left_inv := Function.leftInverse_invFun (by
    intro p q h
    apply stamp_injective hT
    exact congrArg Subtype.val h)
  right_inv := Function.rightInverse_invFun (stamp_surjective_nonneg hT)

@[simp] theorem coe_equivTime {T : ℝ} (hT : 0 < T) (p : Point a d) :
    ((equivTime T hT p : Time) : ℝ) = stamp T p := rfl

theorem before_iff_equivTime_lt {T : ℝ} (hT : 0 < T)
    (p q : Point a d) : before p q ↔ equivTime T hT p < equivTime T hT q := by
  change normalized p < normalized q ↔ normalized p * T < normalized q * T
  constructor
  · exact fun h => mul_lt_mul_of_pos_right h hT
  · intro h
    by_contra hn
    have hge : normalized q ≤ normalized p := le_of_not_gt hn
    exact (not_le_of_gt h) (mul_le_mul_of_nonneg_right hge hT.le)

end Point
end
end Temporal.TwoBlockTime
