module

public import Common.Queue
public import Common.Labels

/-!
# A strict-time fooling family for maximum latency

The arrival schedules below are strictly increasing and share their final
timestamp.  A departure schedule derived from either arrival schedule starts
after that common endpoint when all arrivals lie in a window shorter than the
latency bound.  Distinct arrival schedules are separated by one such common
departure suffix.
-/

@[expose] public section

namespace LHA.Words

noncomputable section

def StrictSchedule {n : ℕ} (s : Fin n → ℝ) : Prop :=
  ∀ ⦃i j⦄, i < j → s i < s j

def DeadlineBound {n : ℕ} (arr dep : Fin n → ℝ) (δ : ℝ) : Prop :=
  ∀ i, dep i ≤ arr i + δ

def After (T : ℝ) {n : ℕ} (s : Fin n → ℝ) : Prop :=
  ∀ i, T < s i

def deadlineSuffix {n : ℕ} (arr : Fin n → ℝ) (δ : ℝ) : Fin n → ℝ :=
  fun i => arr i + δ

theorem deadlineSuffix_strict {n : ℕ} {arr : Fin n → ℝ}
    (harr : StrictSchedule arr) (δ : ℝ) :
    StrictSchedule (deadlineSuffix arr δ) := by
  intro i j hij
  simpa [deadlineSuffix, add_comm] using add_lt_add_right (harr hij) δ

theorem deadlineSuffix_after {n : ℕ} {arr : Fin n → ℝ} {T δ : ℝ}
    (hwindow : ∀ i, T - δ < arr i) :
    After T (deadlineSuffix arr δ) := by
  intro i
  dsimp [deadlineSuffix]
  linarith [hwindow i]

@[simp]
theorem deadlineBound_own_suffix {n : ℕ} (arr : Fin n → ℝ) (δ : ℝ) :
    DeadlineBound arr (deadlineSuffix arr δ) δ := by
  intro i
  rfl

/-- If one arrival occurs later in `later` than in `earlier`, the deadlines of
`later` form a departure suffix accepted for `later` and rejected for
`earlier`. -/
theorem later_suffix_distinguishes {n : ℕ} {earlier later : Fin n → ℝ}
    {i : Fin n} (hi : earlier i < later i) (δ : ℝ) :
    DeadlineBound later (deadlineSuffix later δ) δ ∧
      ¬ DeadlineBound earlier (deadlineSuffix later δ) δ := by
  constructor
  · exact deadlineBound_own_suffix later δ
  · intro h
    have := h i
    dsimp [deadlineSuffix] at this
    linarith

/-- Any two distinct strict arrival schedules can be distinguished by taking
the deadline suffix of one of them.  Both prefixes may be required separately
to share an endpoint and lie in a short window; those conditions ensure that
the selected suffix is a legal common continuation. -/
theorem distinct_schedules_have_distinguishing_suffix {n : ℕ}
    {left right : Fin n → ℝ} (hne : left ≠ right) (δ : ℝ) :
    (∃ dep,
        DeadlineBound left dep δ ∧ ¬ DeadlineBound right dep δ) ∨
      (∃ dep,
        DeadlineBound right dep δ ∧ ¬ DeadlineBound left dep δ) := by
  have hpoint : ∃ i, left i ≠ right i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨i, hi⟩ := hpoint
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · right
    exact ⟨deadlineSuffix right δ, later_suffix_distinguishes hlt δ⟩
  · left
    exact ⟨deadlineSuffix left δ, later_suffix_distinguishes hgt δ⟩

/-- Under the short-window assumption, the distinguishing suffix begins
strictly after the common endpoint of the two arrival prefixes and itself has
strictly increasing timestamps. -/
theorem strict_common_suffix {n : ℕ} {arr : Fin n → ℝ} {T δ : ℝ}
    (hstrict : StrictSchedule arr)
    (hwindow : ∀ i, T - δ < arr i) :
    StrictSchedule (deadlineSuffix arr δ) ∧
      After T (deadlineSuffix arr δ) := by
  exact ⟨deadlineSuffix_strict hstrict δ, deadlineSuffix_after hwindow⟩

/-- The distinguishing continuation is a legal strict suffix whenever both
arrival schedules are strict and lie in the open interval `(T - δ, T]`. -/
theorem legal_distinguishing_suffix {n : ℕ} {left right : Fin n → ℝ}
    {T δ : ℝ} (hne : left ≠ right)
    (hleftStrict : StrictSchedule left)
    (hrightStrict : StrictSchedule right)
    (hleftWindow : ∀ i, T - δ < left i)
    (hrightWindow : ∀ i, T - δ < right i) :
    (∃ dep,
        StrictSchedule dep ∧ After T dep ∧
          DeadlineBound left dep δ ∧ ¬ DeadlineBound right dep δ) ∨
      (∃ dep,
        StrictSchedule dep ∧ After T dep ∧
          DeadlineBound right dep δ ∧ ¬ DeadlineBound left dep δ) := by
  have hpoint : ∃ i, left i ≠ right i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨i, hi⟩ := hpoint
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · right
    refine ⟨deadlineSuffix right δ,
      deadlineSuffix_strict hrightStrict δ,
      deadlineSuffix_after hrightWindow, ?_⟩
    exact later_suffix_distinguishes hlt δ
  · left
    refine ⟨deadlineSuffix left δ,
      deadlineSuffix_strict hleftStrict δ,
      deadlineSuffix_after hleftWindow, ?_⟩
    exact later_suffix_distinguishes hgt δ

end

end LHA.Words
