module

public import STL.Intervals.Rational.Grid
public import STL.TemporalEF

/-!
# Lifting order equivalence to metric equivalence

Matched phase points use the same grid cell. Their relative order determines
all comparisons with grid-aligned thresholds, so an order-game strategy
lifts to the EF game of `TemporalEF`.
-/

@[expose] public section

namespace STL.RationalIntervals

noncomputable section

open Temporal
open Temporal.OrderEF (Model Position)

namespace MetricLift

abbrev TimedPosition := Temporal.TPTLFullEF.Position
abbrev TimedEF := STL.TemporalEF.EF

structure Data {Label : Type} (T : ℝ) (ps : List Predicate) (Is : List (Set ℝ))
    (M N : Model Label Phase) (s s' : Signal) : Prop where
  orderLeft : ∀ p q, M.before p q ↔ coord p < coord q
  orderRight : ∀ p q, N.before p q ↔ coord p < coord q
  atom : ∀ n p q, M.label p = N.label q →
    AtomsAgree ps (s (stamp T n p)) (s' (stamp T n q))
  delay : ∀ n m p u v w,
    (coord p < coord u ↔ coord v < coord w) →
    (coord u < coord p ↔ coord w < coord v) →
    ∀ I ∈ Is, (stamp T m u - stamp T n p ∈ I ↔ stamp T m w - stamp T n v ∈ I)

def timedPosition {ι : Type} (T : ℝ) (hT : 0 < T) (period : ι → ℕ)
    (P : Position ι Phase Phase) : TimedPosition ι where
  left i := timed T hT (period i) (P.left i)
  right i := timed T hT (period i) (P.right i)

theorem partialIso {Label : Type} {T : ℝ} (hT : 0 < T)
    {ps Is} {M N : Model Label Phase} {s s'} (D : Data T ps Is M N s s')
    {ι : Type} {P : Position ι Phase Phase}
    (h : OrderEF.PartialIso M N P) (period : ι → ℕ) :
    STL.TemporalEF.PartialIso ps Is s s' (timedPosition T hT period P) := by
  have ho (i j) : coord (P.left i) < coord (P.left j) ↔
      coord (P.right i) < coord (P.right j) :=
    (D.orderLeft _ _).symm.trans ((h.order i j).trans (D.orderRight _ _))
  constructor
  · intro i p hp
    exact D.atom (period i) (P.left i) (P.right i) (h.label i) p hp
  · intro i j
    exact stamp_order hT (ho i j)
  · intro i j I hI
    exact D.delay (period j) (period i) (P.left j) (P.left i)
      (P.right j) (P.right i) (ho j i) (ho i j) I hI

theorem lift {Label : Type} {T : ℝ} (hT : 0 < T)
    {ps Is} {M N : Model Label Phase} {s s'} (D : Data T ps Is M N s s')
    {q : ℕ} {ι : Type} {P : Position ι Phase Phase}
    (h : OrderEF.EF M N q P) (period : ι → ℕ) :
    TimedEF ps Is s s' q (timedPosition T hT period P) := by
  induction q generalizing ι with
  | zero => exact partialIso hT D h period
  | succ q ih =>
      refine ⟨partialIso hT D h.1 period, ?_, ?_⟩
      · intro t
        obtain ⟨n, p, ht⟩ := stamp_surjective hT t
        obtain ⟨v, hv⟩ := h.2.1 p
        refine ⟨timed T hT n v, ?_⟩
        have hr := ih hv (fun i : Option ι => i.elim n period)
        convert hr using 1
        ext i
        all_goals cases i
        · exact congrArg Subtype.val ht.symm
        · rfl
        · rfl
        · rfl
      · intro t
        obtain ⟨n, p, ht⟩ := stamp_surjective hT t
        obtain ⟨v, hv⟩ := h.2.2 p
        refine ⟨timed T hT n v, ?_⟩
        have hr := ih hv (fun i : Option ι => i.elim n period)
        convert hr using 1
        ext i
        all_goals cases i
        · rfl
        · rfl
        · exact congrArg Subtype.val ht.symm
        · rfl

theorem grid_delay {T : ℝ} (hT : 0 < T) {qs : List ℚ} {Is : List (Set ℝ)}
    (hgrid : ∀ q ∈ qs, ∃ k : ℕ, (q : ℝ) = k * T)
    (hsets : ∀ x y, SameThresholds qs x y → ∀ I ∈ Is, (x ∈ I ↔ y ∈ I))
    (n m : ℕ) (p u v w : Phase)
    (hf : coord p < coord u ↔ coord v < coord w)
    (hb : coord u < coord p ↔ coord w < coord v) :
    ∀ I ∈ Is, (stamp T m u - stamp T n p ∈ I ↔ stamp T m w - stamp T n v ∈ I) := by
  apply hsets
  intro q hq
  obtain ⟨k, hk⟩ := hgrid q hq
  rw [hk]
  exact stamp_metric hT hf hb

end MetricLift
end

end STL.RationalIntervals
