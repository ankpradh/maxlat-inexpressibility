module

public import TPTL.OrderEF

/-! Finite logical signatures of serialized, unit-increment count blocks. -/

@[expose] public section

namespace STL.CountBlocks

open Temporal.OrderEF

noncomputable section

abbrev UnitInterval := Set.Ico (0 : ℝ) 1

def zeroUnit : UnitInterval := ⟨0, by norm_num⟩

def steps (n : ℕ) (x : UnitInterval) : ℕ := ⌊((n : ℝ) + 1) * x.val⌋₊

theorem steps_le (n : ℕ) (x : UnitInterval) : steps n x ≤ n := by
  have h0 : 0 ≤ ((n : ℝ) + 1) * x.val := mul_nonneg (by positivity) x.property.1
  have h1 : ((n : ℝ) + 1) * x.val < (n : ℝ) + 1 := by
    nlinarith [x.property.2]
  have := (Nat.floor_lt h0).mpr (show ((n : ℝ) + 1) * x.val < ((n + 1 : ℕ) : ℝ) by
    simpa using h1)
  exact Nat.le_of_lt_succ this

@[simp] theorem steps_zero (n : ℕ) : steps n zeroUnit = 0 := by
  simp [steps, zeroUnit]

def tick (n : ℕ) (i : Fin n) : UnitInterval :=
  ⟨((i.val : ℝ) + 1) / ((n : ℝ) + 1), by
    constructor
    · positivity
    · apply (div_lt_one (by positivity : 0 < (n : ℝ) + 1)).mpr
      have hi : (i.val : ℝ) < n := by exact_mod_cast i.isLt
      linarith⟩

theorem tick_pos (n : ℕ) (i : Fin n) : 0 < (tick n i).val := by
  dsimp [tick]
  positivity

theorem tick_strictMono (n : ℕ) : StrictMono (tick n) := by
  intro i j hij
  change ((i.val : ℝ) + 1) / ((n : ℝ) + 1) <
    ((j.val : ℝ) + 1) / ((n : ℝ) + 1)
  apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
  have hcast : (i.val : ℝ) < j.val := by exact_mod_cast hij
  linarith

theorem lt_steps_iff (n : ℕ) (i : Fin n) (x : UnitInterval) :
    i.val < steps n x ↔ (tick n i).val ≤ x.val := by
  rw [Nat.lt_iff_add_one_le, steps,
    Nat.le_floor_iff (mul_nonneg (by positivity) x.property.1)]
  simp only [Nat.cast_add, Nat.cast_one, tick]
  rw [div_le_iff₀ (by positivity)]
  rw [mul_comm]

def blockModel {Label : Type} (c : ℕ → Label) (lo n : ℕ) :
    Model Label UnitInterval where
  label x := c (lo + steps n x)
  before x y := x < y

theorem EF.relabel {Label Label' α β ι : Type}
    {M : Model Label α} {N : Model Label β} {q : ℕ}
    {P : Position ι α β} (h : EF M N q P) (f : Label → Label') :
    EF ⟨fun a => f (M.label a), M.before⟩
      ⟨fun b => f (N.label b), N.before⟩ q P := by
  induction q generalizing ι with
  | zero => exact ⟨fun i => congrArg f (h.label i), h.order⟩
  | succ q ih =>
      refine ⟨⟨fun i => congrArg f (h.1.label i), h.1.order⟩, ?_, ?_⟩
      · intro a
        obtain ⟨b, hb⟩ := h.2.1 a
        exact ⟨b, ih hb⟩
      · intro b
        obtain ⟨a, ha⟩ := h.2.2 b
        exact ⟨a, ih ha⟩

/-- Two cuts agree on the current colour and on both remaining logical types.
The total count `N` stays fixed, so departure predicates may depend arbitrarily
on that total. No regularity assumption is made about `c`. -/
theorem indistinguishable_cuts {Label : Type} [Fintype Label] [DecidableEq Label]
    (q : ℕ) (c : ℕ → Label) :
    ∃ N r s : ℕ, r < s ∧ s < N ∧ c r = c s ∧
      EF (blockModel c 0 r) (blockModel c 0 s) q (emptyPosition _ _) ∧
      EF (blockModel c r (N - r)) (blockModel c s (N - s)) q
        (emptyPosition _ _) := by
  classical
  let S := Signature Label q Empty × Signature Label q Empty × Label
  let N := Fintype.card S + 1
  let f : Fin N → S := fun i =>
    (signature q (blockModel c 0 i.val) Empty.elim,
      signature q (blockModel c i.val (N - i.val)) Empty.elim, c i.val)
  have hn : ¬ Function.Injective f := by
    intro hi
    have := Fintype.card_le_of_injective f hi
    simp only [Fintype.card_fin] at this
    dsimp [N] at this
    omega
  obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp hn
  have choose_cuts (i j : Fin N) (hij : i < j) (heq : f i = f j) :
      ∃ N r s : ℕ, r < s ∧ s < N ∧ c r = c s ∧
        EF (blockModel c 0 r) (blockModel c 0 s) q (emptyPosition _ _) ∧
        EF (blockModel c r (N - r)) (blockModel c s (N - s)) q
          (emptyPosition _ _) := by
    refine ⟨N, i.val, j.val, hij, j.isLt, congrArg (fun x => x.2.2) heq, ?_, ?_⟩
    · apply signature_eq_ef q
      exact congrArg Prod.fst heq
    · apply signature_eq_ef q
      exact congrArg (fun x => x.2.1) heq
  rcases lt_or_gt_of_ne hne with h | h
  · exact choose_cuts i j h heq
  · exact choose_cuts j i h heq.symm

end

end STL.CountBlocks
