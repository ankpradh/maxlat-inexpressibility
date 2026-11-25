module

public import STL.DelaySets
public import TPTL.FullEF

/-!
# Preservation of continuous-time STL under an EF game

Positions retain selected nonnegative times. Partial isomorphisms preserve
the formula's atoms, time order, and delay tests. The preservation theorem
covers all three until conventions and arbitrary sets of delays.
-/

@[expose] public section

namespace STL.TemporalEF

noncomputable section

attribute [local instance] Classical.propDecidable

open Temporal (Time)
open Temporal.TPTLFullEF (Position)

def rank : Formula → ℕ
  | .atom _ | .top => 0
  | .neg φ => rank φ
  | .and φ ψ => max (rank φ) (rank ψ)
  | .until _ φ ψ => max (rank ψ + 1) (rank φ + 2)

structure PartialIso (ps : List Predicate) (Is : List (Set ℝ))
    (s s' : Signal) {ι : Type} (P : Position ι) : Prop where
  atom : ∀ i p, p ∈ ps → (p (s (P.left i)) ↔ p (s' (P.right i)))
  order : ∀ i j, P.left i < P.left j ↔ P.right i < P.right j
  delay : ∀ i j I, I ∈ Is →
    ((P.left i : ℝ) - P.left j ∈ I ↔ (P.right i : ℝ) - P.right j ∈ I)

def EF (ps : List Predicate) (Is : List (Set ℝ)) (s s' : Signal) :
    ℕ → {ι : Type} → Position ι → Prop
  | 0, _, P => PartialIso ps Is s s' P
  | q + 1, _, P => PartialIso ps Is s s' P ∧
      (∀ t : Time, ∃ u : Time, EF ps Is s s' q (P.extend t u)) ∧
      (∀ u : Time, ∃ t : Time, EF ps Is s s' q (P.extend t u))

theorem EF.partialIso {ps Is s s' q ι} {P : Position ι}
    (h : EF ps Is s s' q P) : PartialIso ps Is s s' P := by
  cases q with
  | zero => exact h
  | succ q => exact h.1

theorem PartialIso.le {ps Is s s' ι} {P : Position ι}
    (h : PartialIso ps Is s s' P) (i j : ι) :
    P.left i ≤ P.left j ↔ P.right i ≤ P.right j := by
  simpa only [not_lt] using not_congr (h.order j i)

theorem PartialIso.witness {ps Is s s' ι} {P : Position ι}
    (h : PartialIso ps Is s s' P) (c : UntilConvention) (i j : ι) :
    witnessOrder c (P.left i) (P.left j) ↔
      witnessOrder c (P.right i) (P.right j) := by
  cases c with
  | strict => exact h.order i j
  | halfOpen => exact h.le i j
  | closed => exact h.le i j

theorem PartialIso.middle {ps Is s s' ι} {P : Position ι}
    (h : PartialIso ps Is s s' P) (c : UntilConvention) (i j k : ι) :
    intermediate c (P.left i) (P.left j) (P.left k) ↔
      intermediate c (P.right i) (P.right j) (P.right k) := by
  cases c with
  | strict => exact and_congr (h.order i k) (h.order k j)
  | halfOpen => exact and_congr (h.le i k) (h.order k j)
  | closed => exact and_congr (h.le i k) (h.le k j)

/-- History-sensitive EF equivalence preserves exactly `STL.sat`, including
its quantification over all nonnegative real witnesses and intermediate times. -/
theorem preserves (c : UntilConvention) (φ : Formula)
    {ps : List Predicate} {Is : List (Set ℝ)} {s s' : Signal}
    (ha : ∀ p ∈ atoms φ, p ∈ ps) (hI : ∀ I ∈ delays φ, I ∈ Is)
    {q : ℕ} {ι : Type} {P : Position ι}
    (hg : EF ps Is s s' q P) (hr : rank φ ≤ q) (current : ι) :
    sat c s φ (P.left current) ↔ sat c s' φ (P.right current) := by
  induction φ generalizing q ι with
  | atom p => exact hg.partialIso.atom current p (ha p (by simp [atoms]))
  | top => exact Iff.rfl
  | neg φ ih =>
      exact not_congr (ih (by simpa [atoms] using ha) (by simpa [delays] using hI)
        hg hr current)
  | and φ ψ ihφ ihψ =>
      apply and_congr
      · exact ihφ (fun p hp => ha p (by simp [atoms, hp]))
          (fun I hI' => hI I (by simp [delays, hI'])) hg
          ((Nat.le_max_left _ _).trans hr) current
      · exact ihψ (fun p hp => ha p (by simp [atoms, hp]))
          (fun I hI' => hI I (by simp [delays, hI'])) hg
          ((Nat.le_max_right _ _).trans hr) current
  | «until» I φ ψ ihφ ihψ =>
      have haφ : ∀ p ∈ atoms φ, p ∈ ps := fun p hp => ha p (by simp [atoms, hp])
      have haψ : ∀ p ∈ atoms ψ, p ∈ ps := fun p hp => ha p (by simp [atoms, hp])
      have hIφ : ∀ J ∈ delays φ, J ∈ Is := fun J hJ => hI J (by simp [delays, hJ])
      have hIψ : ∀ J ∈ delays ψ, J ∈ Is := fun J hJ => hI J (by simp [delays, hJ])
      have hmem : I ∈ Is := hI I (by simp [delays])
      cases q with
      | zero => simp [rank] at hr
      | succ r =>
          have hψr : rank ψ ≤ r := by simp only [rank, max_le_iff] at hr; omega
          have hφr : rank φ + 1 ≤ r := by simp only [rank, max_le_iff] at hr; omega
          constructor
          · rintro ⟨u, hu, ho, hd, hψ, hleft⟩
            let u' : Time := ⟨u, hu⟩
            obtain ⟨v, hv⟩ := hg.2.1 u'
            refine ⟨v, v.property, (hv.partialIso.witness c (some current) none).mp ho,
              (hv.partialIso.delay none (some current) I hmem).mp hd,
              (ihψ haψ hIψ hv hψr none).mp hψ, ?_⟩
            intro z hz hmiddle
            cases r with
            | zero => omega
            | succ k =>
                let z' : Time := ⟨z, hz⟩
                obtain ⟨y, hy⟩ := hv.2.2 z'
                have hbetween :=
                  (hy.partialIso.middle c (some (some current)) (some none) none).mpr
                    hmiddle
                exact (ihφ haφ hIφ hy (by omega) none).mp
                  (hleft y y.property hbetween)
          · rintro ⟨v, hv, ho, hd, hψ, hleft⟩
            let v' : Time := ⟨v, hv⟩
            obtain ⟨u, hu⟩ := hg.2.2 v'
            refine ⟨u, u.property, (hu.partialIso.witness c (some current) none).mpr ho,
              (hu.partialIso.delay none (some current) I hmem).mpr hd,
              (ihψ haψ hIψ hu hψr none).mpr hψ, ?_⟩
            intro y hy hmiddle
            cases r with
            | zero => omega
            | succ k =>
                let y' : Time := ⟨y, hy⟩
                obtain ⟨z, hz⟩ := hu.2.1 y'
                have hbetween :=
                  (hz.partialIso.middle c (some (some current)) (some none) none).mp
                    hmiddle
                exact (ihφ haφ hIφ hz (by omega) none).mpr
                  (hleft z z.property hbetween)

def initial : Position Unit where
  left _ := 0
  right _ := 0

theorem preserves_at_zero (c : UntilConvention) (φ : Formula) {s s' : Signal}
    (h : EF (atoms φ) (delays φ) s s' (rank φ) initial) :
    sat c s φ 0 ↔ sat c s' φ 0 := by
  exact preserves c φ (fun _ hp => hp) (fun _ hI => hI) h le_rfl ()

end

end STL.TemporalEF
