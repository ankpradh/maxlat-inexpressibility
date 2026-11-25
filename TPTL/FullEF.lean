module

public import TPTL.ClockVocabulary

/-!
# A history-sensitive Ehrenfeucht--Fraisse game for TPTL

Every time selected during the game remains in the position.  A freeze
valuation is represented by pointers to those times.  Consequently the
partial-isomorphism condition compares a new current time with every time
that may still be stored in a clock.
-/

@[expose] public section

namespace Temporal.TPTLFullEF

open Temporal

universe u v w

/-- The two matched tuples of times in a game position. -/
@[ext] structure Position (ι : Type w) where
  left : ι → Time
  right : ι → Time

namespace Position

/-- Add one matched pair of times to a position.  The new pair has index
`none`; the old indices are embedded by `some`. -/
def extend (P : Position ι) (t s : Time) : Position (Option ι) where
  left
    | none => t
    | some i => P.left i
  right
    | none => s
    | some i => P.right i

@[simp] theorem extend_left_none (P : Position ι) (t s : Time) :
    (P.extend t s).left none = t := rfl

@[simp] theorem extend_right_none (P : Position ι) (t s : Time) :
    (P.extend t s).right none = s := rfl

@[simp] theorem extend_left_some (P : Position ι) (t s : Time) (i : ι) :
    (P.extend t s).left (some i) = P.left i := rfl

@[simp] theorem extend_right_some (P : Position ι) (t s : Time) (i : ι) :
    (P.extend t s).right (some i) = P.right i := rfl

end Position

/-- The metric atoms relevant to a formula.  The clock name is not part of
the relation: a valuation supplies the history index stored in that clock. -/
def UsesOnly (E : ClockCmp → ℚ → Prop) : TPTL AP Clock → Prop
  | .atom _ => True
  | .clock _ op c => E op c
  | .neg φ => UsesOnly E φ
  | .and φ ψ => UsesOnly E φ ∧ UsesOnly E ψ
  | .reset _ φ => UsesOnly E φ
  | .until φ ψ => UsesOnly E φ ∧ UsesOnly E ψ

theorem UsesOnly.mono {E F : ClockCmp → ℚ → Prop}
    {φ : TPTL AP Clock} (h : UsesOnly E φ)
    (hsub : ∀ op c, E op c → F op c) : UsesOnly F φ := by
  induction φ with
  | atom => trivial
  | clock x op c => exact hsub op c h
  | neg φ ih => exact ih h
  | reset x φ ih => exact ih h
  | and φ ψ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩
  | «until» φ ψ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩

/-- Quantifier rank of the standard first-order translation.  An until
endpoint uses one quantified time; checking every intermediate time uses a
second one.  Freeze itself introduces no quantified time. -/
def Rank : TPTL AP Clock → ℕ
  | .atom _ => 0
  | .clock _ _ _ => 0
  | .neg φ => Rank φ
  | .and φ ψ => max (Rank φ) (Rank ψ)
  | .reset _ φ => Rank φ
  | .until φ ψ => max (Rank ψ + 1) (Rank φ + 2)

/-- Atomic agreement of two histories.  Besides labels and order, it records
all clock comparisons belonging to the chosen finite metric vocabulary. -/
structure PartialIso (E : ClockCmp → ℚ → Prop) (κ μ : Trace AP)
    (P : Position ι) : Prop where
  label : ∀ i, κ (P.left i) = μ (P.right i)
  order : ∀ i j, P.left i < P.left j ↔ P.right i < P.right j
  metric : ∀ i j op c, E op c →
    (op.Holds (((P.left i : Time) : ℝ) - (P.left j : ℝ)) c ↔
      op.Holds (((P.right i : Time) : ℝ) - (P.right j : ℝ)) c)

/-- The ordinary back-and-forth game on the timed structures.  Moves range
over all nonnegative real times. -/
def EF (E : ClockCmp → ℚ → Prop) (κ μ : Trace AP) :
    (q : ℕ) → {ι : Type w} → Position ι → Prop
  | 0, _, P => PartialIso E κ μ P
  | q + 1, _, P =>
      PartialIso E κ μ P ∧
      (∀ t : Time, ∃ s : Time, EF E κ μ q (P.extend t s)) ∧
      (∀ s : Time, ∃ t : Time, EF E κ μ q (P.extend t s))

theorem EF.partialIso {E : ClockCmp → ℚ → Prop} {κ μ : Trace AP}
    {q : ℕ} {P : Position ι} (h : EF E κ μ q P) :
    PartialIso E κ μ P := by
  cases q with
  | zero => exact h
  | succ q => exact h.1

theorem EF.forward {E : ClockCmp → ℚ → Prop} {κ μ : Trace AP}
    {q : ℕ} {P : Position ι} (h : EF E κ μ (q + 1) P) (t : Time) :
    ∃ s : Time, EF E κ μ q (P.extend t s) :=
  h.2.1 t

theorem EF.reverse {E : ClockCmp → ℚ → Prop} {κ μ : Trace AP}
    {q : ℕ} {P : Position ι} (h : EF E κ μ (q + 1) P) (s : Time) :
    ∃ t : Time, EF E κ μ q (P.extend t s) :=
  h.2.2 s

/-- A winning history-sensitive EF strategy preserves TPTL.  Clock
valuations on the two traces are obtained from the same map into the game
history. -/
theorem preserves [DecidableEq Clock]
    {E : ClockCmp → ℚ → Prop} {κ μ : Trace AP}
    (φ : TPTL AP Clock) (huses : UsesOnly E φ)
    {q : ℕ} {P : Position ι} (hgame : EF E κ μ q P)
    (hRank : Rank φ ≤ q) (env : Clock → ι) (current : ι) :
    TPTL.Sat κ (P.left current) (fun x => (P.left (env x) : ℝ)) φ ↔
      TPTL.Sat μ (P.right current) (fun x => (P.right (env x) : ℝ)) φ := by
  induction φ generalizing q ι P env current with
  | atom a =>
      have hlabel := hgame.partialIso.label current
      constructor
      · intro ha
        change a ∈ μ (P.right current)
        rw [← hlabel]
        exact ha
      · intro ha
        change a ∈ κ (P.left current)
        rw [hlabel]
        exact ha
  | clock x op c =>
      exact hgame.partialIso.metric current (env x) op c huses
  | neg φ ih =>
      exact not_congr (ih huses hgame hRank env current)
  | and φ ψ ihφ ihψ =>
      have hφ : Rank φ ≤ q := (Nat.le_max_left _ _).trans hRank
      have hψ : Rank ψ ≤ q := (Nat.le_max_right _ _).trans hRank
      exact and_congr (ihφ huses.1 hgame hφ env current)
        (ihψ huses.2 hgame hψ env current)
  | reset x φ ih =>
      have h := ih huses hgame hRank (Function.update env x current) current
      have hleft :
          (fun y => (P.left (Function.update env x current y) : ℝ)) =
            Function.update (fun y => (P.left (env y) : ℝ)) x
              (P.left current : ℝ) := by
        funext y
        by_cases hy : y = x <;> simp [Function.update, hy]
      have hright :
          (fun y => (P.right (Function.update env x current y) : ℝ)) =
            Function.update (fun y => (P.right (env y) : ℝ)) x
              (P.right current : ℝ) := by
        funext y
        by_cases hy : y = x <;> simp [Function.update, hy]
      simpa only [TPTL.Sat, ← hleft, ← hright] using h
  | «until» φ ψ ihφ ihψ =>
      cases q with
      | zero => simp [Rank] at hRank
      | succ r =>
          have hψr : Rank ψ ≤ r := by
            have : Rank ψ + 1 ≤ r + 1 :=
              (Nat.le_max_left _ _).trans hRank
            omega
          have hφr : Rank φ + 1 ≤ r := by
            have : Rank φ + 2 ≤ r + 1 :=
              (Nat.le_max_right _ _).trans hRank
            omega
          constructor
          · rintro ⟨u, htu, hψu, hmiddle⟩
            obtain ⟨v, huv⟩ := hgame.forward u
            let env₁ : Clock → Option ι := fun x => some (env x)
            have horderEnd := huv.partialIso.order (some current) none
            have hsv : P.right current < v := horderEnd.mp htu
            refine ⟨v, hsv, ?_, ?_⟩
            · exact (ihψ huses.2 huv hψr env₁ none).mp hψu
            · intro z hsz hzv
              cases r with
              | zero => omega
              | succ k =>
                  obtain ⟨y, hyz⟩ := huv.reverse z
                  let env₂ : Clock → Option (Option ι) :=
                    fun x => some (some (env x))
                  have hleft := hyz.partialIso.order (some (some current)) none
                  have hright := hyz.partialIso.order none (some none)
                  have hty : P.left current < y := hleft.mpr hsz
                  have hyu : y < u := hright.mpr hzv
                  have hφk : Rank φ ≤ k := by omega
                  exact (ihφ huses.1 hyz hφk env₂ none).mp
                    (hmiddle y hty hyu)
          · rintro ⟨v, hsv, hψv, hmiddle⟩
            obtain ⟨u, huv⟩ := hgame.reverse v
            let env₁ : Clock → Option ι := fun x => some (env x)
            have horderEnd := huv.partialIso.order (some current) none
            have htu : P.left current < u := horderEnd.mpr hsv
            refine ⟨u, htu, ?_, ?_⟩
            · exact (ihψ huses.2 huv hψr env₁ none).mpr hψv
            · intro y hty hyu
              cases r with
              | zero => omega
              | succ k =>
                  obtain ⟨z, hyz⟩ := huv.forward y
                  let env₂ : Clock → Option (Option ι) :=
                    fun x => some (some (env x))
                  have hleft := hyz.partialIso.order (some (some current)) none
                  have hright := hyz.partialIso.order none (some none)
                  have hsz : P.right current < z := hleft.mp hty
                  have hzv : z < v := hright.mp hyu
                  have hφk : Rank φ ≤ k := by omega
                  exact (ihφ huses.1 hyz hφk env₂ none).mpr
                    (hmiddle z hsz hzv)

/-- Initial histories contain time zero on both sides. -/
def initial : Position Unit where
  left _ := 0
  right _ := 0

theorem preserves_holds [DecidableEq Clock]
    {E : ClockCmp → ℚ → Prop} {κ μ : Trace AP}
    (φ : TPTL AP Clock) (huses : UsesOnly E φ)
    {q : ℕ} (hgame : EF E κ μ q initial) (hRank : Rank φ ≤ q) :
    TPTL.Holds κ φ ↔ TPTL.Holds μ φ := by
  simpa [TPTL.Holds, initial] using
    preserves φ huses hgame hRank (fun _ => ()) ()

end Temporal.TPTLFullEF
