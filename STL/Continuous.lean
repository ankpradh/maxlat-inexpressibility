module

public import Common.Queue
public import Common.FiniteColouring
public import Mathlib.Data.List.Dedup

/-!
# Continuous-time STL over cumulative arrival and departure counts

All temporal witnesses and intermediate points range over nonnegative real
times. Atomic predicates are arbitrary predicates of the current numerical
pair. Intervals may be bounded, unbounded, open, closed, or punctual.

The three until conventions below cover strict until, the usual half-open
non-strict until, and the convention that also tests the left operand at the
witness time. No signal-value freezing or robustness-valued terms are added.
-/

@[expose] public section

namespace STL

open Common.Queue

noncomputable section

abbrev Signal := ℝ → ℝ × ℝ
abbrev Predicate := (ℝ × ℝ) → Prop

inductive UntilConvention where
  | strict
  | halfOpen
  | closed

def witnessOrder : UntilConvention → ℝ → ℝ → Prop
  | .strict, t, u => t < u
  | .halfOpen, t, u => t ≤ u
  | .closed, t, u => t ≤ u

def intermediate : UntilConvention → ℝ → ℝ → ℝ → Prop
  | .strict, t, u, v => t < v ∧ v < u
  | .halfOpen, t, u, v => t ≤ v ∧ v < u
  | .closed, t, u, v => t ≤ v ∧ v ≤ u

inductive Formula where
  | atom (p : Predicate)
  | top
  | neg (φ : Formula)
  | and (φ ψ : Formula)
  | until (I : Set ℝ) (φ ψ : Formula)

def atoms : Formula → List Predicate
  | .atom p => [p]
  | .top => []
  | .neg φ => atoms φ
  | .and φ ψ => atoms φ ++ atoms ψ
  | .until _ φ ψ => atoms φ ++ atoms ψ

def sat (convention : UntilConvention) (signal : Signal) : Formula → ℝ → Prop
  | .atom p, t => p (signal t)
  | .top, _ => True
  | .neg φ, t => ¬ sat convention signal φ t
  | .and φ ψ, t => sat convention signal φ t ∧ sat convention signal ψ t
  | .until I φ ψ, t =>
      ∃ u, 0 ≤ u ∧ witnessOrder convention t u ∧ u - t ∈ I ∧
        sat convention signal ψ u ∧
        ∀ v, 0 ≤ v → intermediate convention t u v → sat convention signal φ v

def AtomsAgree (ps : List Predicate) (x y : ℝ × ℝ) : Prop :=
  ∀ p ∈ ps, p x ↔ p y

def SignalsAgree (φ : Formula) (s s' : Signal) : Prop :=
  ∀ t, 0 ≤ t → AtomsAgree (atoms φ) (s t) (s' t)

theorem sat_congr (convention : UntilConvention) (φ : Formula)
    {s s' : Signal} (h : SignalsAgree φ s s') :
    ∀ t, 0 ≤ t → (sat convention s φ t ↔ sat convention s' φ t) := by
  induction φ with
  | atom p =>
      intro t ht
      exact h t ht p (by simp [atoms])
  | top =>
      intro t ht
      exact Iff.rfl
  | neg φ ih =>
      intro t ht
      exact not_congr (ih (fun u hu p hp => h u hu p (by simpa [atoms] using hp)) t ht)
  | and φ ψ ihφ ihψ =>
      intro t ht
      exact and_congr
        (ihφ (fun u hu p hp => h u hu p (by simp [atoms, hp])) t ht)
        (ihψ (fun u hu p hp => h u hu p (by simp [atoms, hp])) t ht)
  | «until» I φ ψ ihφ ihψ =>
      have hφ : SignalsAgree φ s s' := fun u hu p hp => h u hu p (by simp [atoms, hp])
      have hψ : SignalsAgree ψ s s' := fun u hu p hp => h u hu p (by simp [atoms, hp])
      intro t ht
      constructor
      · rintro ⟨u, hu, ho, hI, hright, hleft⟩
        exact ⟨u, hu, ho, hI, (ihψ hψ u hu).mp hright,
          fun v hv hi => (ihφ hφ v hv).mp (hleft v hv hi)⟩
      · rintro ⟨u, hu, ho, hI, hright, hleft⟩
        exact ⟨u, hu, ho, hI, (ihψ hψ u hu).mpr hright,
          fun v hv hi => (ihφ hφ v hv).mpr (hleft v hv hi)⟩

theorem separating_counts (φ : Formula) :
    ∃ C r s : ℕ, r < s ∧ s < C ∧
      AtomsAgree (atoms φ) ((C : ℝ), (r : ℝ)) ((C : ℝ), (s : ℝ)) := by
  classical
  let distinct := (atoms φ).dedup
  let C := 2 ^ distinct.length + 1
  let ps : List (ℕ → Prop) := distinct.map fun p j => p ((C : ℝ), (j : ℝ))
  obtain ⟨r, hr, s, hs, hrs, hagree⟩ :=
    Common.FiniteColouring.homogeneous_pair ps (List.range C) (List.nodup_range)
      (by simp [ps, C])
  have hrC : r < C := List.mem_range.mp hr
  have hsC : s < C := List.mem_range.mp hs
  have hprofile : AtomsAgree (atoms φ) ((C : ℝ), (r : ℝ)) ((C : ℝ), (s : ℝ)) := by
    intro p hp
    exact hagree (fun j : ℕ => p ((C : ℝ), (j : ℝ)))
      (List.mem_map.mpr ⟨p, by simpa [distinct] using hp, rfl⟩)
  by_cases h : r < s
  · exact ⟨C, r, s, h, hsC, hprofile⟩
  · have hsr : s < r := lt_of_le_of_ne (Nat.le_of_not_gt h) (Ne.symm hrs)
    exact ⟨C, s, r, hsr, hrC, fun p hp => (hprofile p hp).symm⟩

/-- Absorb a fixed pointwise transformation into the atomic predicates. -/
def composePredicates (g : (ℝ × ℝ) → ℝ × ℝ) : Formula → Formula
  | .atom p => .atom (fun x => p (g x))
  | .top => .top
  | .neg φ => .neg (composePredicates g φ)
  | .and φ ψ => .and (composePredicates g φ) (composePredicates g ψ)
  | .until I φ ψ => .until I (composePredicates g φ) (composePredicates g ψ)

theorem sat_composePredicates (g : (ℝ × ℝ) → ℝ × ℝ)
    (convention : UntilConvention) (s : Signal) (φ : Formula) :
    ∀ t, sat convention s (composePredicates g φ) t ↔
      sat convention (fun u => g (s u)) φ t := by
  induction φ with
  | atom p => intro t; exact Iff.rfl
  | top => intro t; exact Iff.rfl
  | neg φ ih =>
      intro t
      exact not_congr (ih t)
  | and φ ψ ihφ ihψ =>
      intro t
      exact and_congr (ihφ t) (ihψ t)
  | «until» I φ ψ ihφ ihψ =>
      intro t
      simp only [composePredicates, sat]
      simp_rw [ihφ, ihψ]

end

end STL
