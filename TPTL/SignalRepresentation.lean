module

public import TPTL.IntervalSemantics
public import Mathlib.Order.SuccPred.LinearLocallyFinite
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Finitely variable signals admit timed state sequences

Finite variability is expressed by a set of possible change times that is
finite in every bounded interval. Away from those times the signal is
constant. Values at change times are unrestricted, so isolated events and
either choice of boundary value are included.

Adding the nonnegative integers to the change times makes an unbounded
sequence of cuts without changing the signal. Every cut is represented by
a singleton interval, followed by the open interval up to the next cut.
-/

@[expose] public section

namespace Temporal

noncomputable section

def LocallyFiniteTimes (C : Set Time) : Prop :=
  ∀ H : Time, {t | t ∈ C ∧ t ≤ H}.Finite

def ConstantOff {AP : Type*} (w : Trace AP) (C : Set Time) : Prop :=
  ∀ t u, t ≤ u → (∀ c ∈ C, c ∉ Set.Icc t u) → w t = w u

def FinitelyVariable {AP : Type*} (w : Trace AP) : Prop :=
  ∃ C : Set Time, LocallyFiniteTimes C ∧ ConstantOff w C

def integerTime (n : ℕ) : Time := ⟨n, Nat.cast_nonneg n⟩

theorem integerTime_locallyFinite : LocallyFiniteTimes (Set.range integerTime) := by
  intro H
  obtain ⟨N, hN⟩ := exists_nat_gt (H : ℝ)
  apply ((Finset.range N).finite_toSet.image integerTime).subset
  rintro t ⟨⟨n, rfl⟩, hn⟩
  refine ⟨n, ?_, rfl⟩
  simp only [Finset.mem_coe, Finset.mem_range]
  have : (n : ℝ) < N := lt_of_le_of_lt hn hN
  exact_mod_cast this

theorem LocallyFiniteTimes.union {C D : Set Time}
    (hC : LocallyFiniteTimes C) (hD : LocallyFiniteTimes D) :
    LocallyFiniteTimes (C ∪ D) := by
  intro H
  exact ((hC H).union (hD H)).subset (by
    intro t ht
    rcases ht.1 with h | h
    · exact Or.inl ⟨h, ht.2⟩
    · exact Or.inr ⟨h, ht.2⟩)

structure CutSequence where
  cut : ℕ → Time
  zero : cut 0 = 0
  strict : StrictMono cut
  unbounded : ∀ t : Time, ∃ n, t < cut n

/-- Enumerate a locally finite unbounded set of times in increasing order. -/
theorem exists_cutSequence (C : Set Time) (hC : LocallyFiniteTimes C)
    (hzero : (0 : Time) ∈ C) (hub : ∀ t : Time, ∃ u ∈ C, t < u) :
    ∃ c : CutSequence, Set.range c.cut = C := by
  classical
  let : OrderBot C :=
    { bot := ⟨0, hzero⟩
      bot_le := fun t => t.val.property }
  let : NoMaxOrder C := ⟨fun t => by
    obtain ⟨u, hu, htu⟩ := hub t
    exact ⟨⟨u, hu⟩, htu⟩⟩
  let : LocallyFiniteOrder C := LocallyFiniteOrder.ofFiniteIcc (fun a b => by
    have hf := (hC b).preimage (f := (Subtype.val : C → Time)) Subtype.val_injective.injOn
    exact hf.subset (fun t ht => ⟨t.property, ht.2⟩))
  let : SuccOrder C := LinearLocallyFiniteOrder.succOrder C
  let : PredOrder C := LinearLocallyFiniteOrder.predOrder C
  let e : ℕ ≃o C := orderIsoNatOfLinearSuccPredArch.symm
  have esurj : ∀ u ∈ C, ∃ n, (e n).val = u := by
    intro u hu
    obtain ⟨n, hn⟩ := e.surjective ⟨u, hu⟩
    exact ⟨n, congrArg Subtype.val hn⟩
  let c : CutSequence :=
    { cut := fun n => (e n).val
      zero := by
        have h : e 0 = ⊥ := e.map_bot
        exact congrArg Subtype.val h
      strict := fun _ _ h => e.strictMono h
      unbounded := fun t => by
        obtain ⟨u, hu, htu⟩ := hub t
        obtain ⟨n, hn⟩ := esurj u hu
        exact ⟨n, by simpa [hn] using htu⟩ }
  refine ⟨c, ?_⟩
  ext t
  constructor
  · rintro ⟨n, rfl⟩
    exact (e n).property
  · exact esurj t

namespace CutSequence

variable (c : CutSequence)

theorem locate (t : Time) : ∃ n, c.cut n ≤ t ∧ t < c.cut (n + 1) := by
  let n := Nat.find (c.unbounded t)
  have hn : t < c.cut n := Nat.find_spec (c.unbounded t)
  have hn0 : n ≠ 0 := by
    intro h
    rw [h, c.zero] at hn
    exact not_lt_of_ge t.property hn
  refine ⟨n - 1, ?_, ?_⟩
  · exact le_of_not_gt (Nat.find_min (c.unbounded t) (by omega))
  · simpa [show n - 1 + 1 = n by omega] using hn

def interval (n : ℕ) : Set Time :=
  if n % 2 = 0 then {c.cut (n / 2)}
  else Set.Ioo (c.cut (n / 2)) (c.cut (n / 2 + 1))

@[simp] theorem interval_even (n : ℕ) : c.interval (2 * n) = {c.cut n} := by
  simp [interval]

@[simp] theorem interval_odd (n : ℕ) :
    c.interval (2 * n + 1) = Set.Ioo (c.cut n) (c.cut (n + 1)) := by
  simp [interval, Nat.add_div]

theorem parity (n : ℕ) : ∃ k, n = 2 * k ∨ n = 2 * k + 1 :=
  ⟨n / 2, by omega⟩

theorem interval_nonempty (n : ℕ) : (c.interval n).Nonempty := by
  obtain ⟨k, rfl | rfl⟩ := parity n
  · exact ⟨c.cut k, by simp⟩
  · rw [interval_odd]
    have h := c.strict (Nat.lt_succ_self k)
    refine ⟨⟨((c.cut k : ℝ) + c.cut (k + 1)) / 2, by
      have := (c.cut k).property
      have := (c.cut (k + 1)).property
      positivity⟩, ?_⟩
    change (c.cut k : ℝ) < (c.cut (k + 1) : ℝ) at h
    constructor
    · change (c.cut k : ℝ) < ((c.cut k : ℝ) + c.cut (k + 1)) / 2
      linarith
    · change ((c.cut k : ℝ) + c.cut (k + 1)) / 2 < (c.cut (k + 1) : ℝ)
      linarith

theorem interval_convex (n : ℕ) : (c.interval n).OrdConnected := by
  obtain ⟨k, rfl | rfl⟩ := parity n
  · rw [interval_even]
    exact Set.ordConnected_singleton
  · rw [interval_odd]
    exact Set.ordConnected_Ioo

theorem interval_next (n : ℕ) {t u : Time}
    (ht : t ∈ c.interval n) (hu : u ∈ c.interval (n + 1)) : t < u := by
  obtain ⟨k, rfl | rfl⟩ := parity n
  · simp only [interval_even, Set.mem_singleton_iff] at ht
    simp only [interval_odd, Set.mem_Ioo] at hu
    simpa [ht] using hu.1
  · have he : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [he, interval_even] at hu
    simp only [Set.mem_singleton_iff] at hu
    simp only [interval_odd, Set.mem_Ioo] at ht
    simpa [hu] using ht.2

theorem interval_covers (t : Time) : ∃ n, t ∈ c.interval n := by
  obtain ⟨n, hlo, hhi⟩ := c.locate t
  rcases hlo.eq_or_lt with h | h
  · exact ⟨2 * n, by simp [h]⟩
  · exact ⟨2 * n + 1, by simpa using And.intro h hhi⟩

def sample (n : ℕ) : Time := (c.interval_nonempty n).choose

def presentation {AP : Type*} (w : Trace AP) : TimedStateSequence AP where
  interval := c.interval
  label := fun n => w (c.sample n)
  nonempty := c.interval_nonempty
  convex := c.interval_convex
  ordered := TimedStateSequence.ordered_of_consecutive _
    c.interval_nonempty c.interval_next
  covers := c.interval_covers

theorem no_cut_between {n : ℕ} {t : Time}
    (ht : t ∈ Set.Ioo (c.cut n) (c.cut (n + 1))) :
    t ∉ Set.range c.cut := by
  rintro ⟨j, rfl⟩
  have h₁ := c.strict.lt_iff_lt.mp ht.1
  have h₂ := c.strict.lt_iff_lt.mp ht.2
  omega

theorem presentation_signal {AP : Type*} (w : Trace AP)
    (hw : ConstantOff w (Set.range c.cut)) : (c.presentation w).signal = w := by
  have hconst : ∀ n, ∀ t ∈ c.interval n, ∀ u ∈ c.interval n, w t = w u := by
    intro n t ht u hu
    obtain ⟨k, rfl | rfl⟩ := parity n
    · simp only [interval_even, Set.mem_singleton_iff] at ht hu
      rw [ht, hu]
    · simp only [interval_odd, Set.mem_Ioo] at ht hu
      have hforward : ∀ t u, c.cut k < t → u < c.cut (k + 1) → t ≤ u → w t = w u := by
        intro t u ht hu htu
        apply hw t u htu
        intro v hv htv
        exact c.no_cut_between ⟨ht.trans_le htv.1, htv.2.trans_lt hu⟩ hv
      rcases le_total t u with h | h
      · exact hforward t u ht.1 hu.2 h
      · exact (hforward u t hu.1 ht.2 h).symm
  funext t
  obtain ⟨n, hn⟩ := c.interval_covers t
  rw [(c.presentation w).signal_on_interval hn]
  exact hconst n _ (c.interval_nonempty n).choose_spec t hn

end CutSequence

/-- Every finitely variable signal has a standard interval presentation.
The construction preserves the value at every real time, including cuts. -/
theorem FinitelyVariable.exists_presentation {AP : Type*} {w : Trace AP}
    (hw : FinitelyVariable w) : ∃ κ : TimedStateSequence AP, κ.signal = w := by
  obtain ⟨C, hC, hc⟩ := hw
  let D := C ∪ Set.range integerTime
  have hD : LocallyFiniteTimes D := hC.union integerTime_locallyFinite
  have hzero : (0 : Time) ∈ D := Or.inr ⟨0, by ext; simp [integerTime]⟩
  have hub : ∀ t : Time, ∃ u ∈ D, t < u := by
    intro t
    obtain ⟨n, hn⟩ := exists_nat_gt (t : ℝ)
    exact ⟨integerTime n, Or.inr ⟨n, rfl⟩, hn⟩
  obtain ⟨c, he⟩ := exists_cutSequence D hD hzero hub
  refine ⟨c.presentation w, c.presentation_signal w ?_⟩
  intro t u htu hfree
  exact hc t u htu (fun v hv => hfree v (he ▸ Or.inl hv))

namespace TimedStateSequence

variable {AP : Type*} (κ : TimedStateSequence AP)

def realInterval (n : ℕ) : Set ℝ := Subtype.val '' κ.interval n

theorem realInterval_nonempty (n : ℕ) : (κ.realInterval n).Nonempty :=
  (κ.nonempty n).image _

theorem realInterval_bddBelow (n : ℕ) : BddBelow (κ.realInterval n) :=
  ⟨0, by rintro _ ⟨t, _, rfl⟩; exact t.property⟩

def lowerTime (n : ℕ) : Time :=
  ⟨sInf (κ.realInterval n), le_csInf (κ.realInterval_nonempty n) (by
    rintro _ ⟨t, _, rfl⟩
    exact t.property)⟩

theorem lowerTime_le {n : ℕ} {t : Time} (ht : t ∈ κ.interval n) :
    κ.lowerTime n ≤ t :=
  csInf_le (κ.realInterval_bddBelow n) ⟨t, ht, rfl⟩

theorem le_lowerTime {i j : ℕ} (hij : i < j) {t : Time}
    (ht : t ∈ κ.interval i) : t ≤ κ.lowerTime j := by
  apply le_csInf (κ.realInterval_nonempty j)
  rintro _ ⟨u, hu, rfl⟩
  exact (κ.ordered hij ht hu).le

/-- Progress of the interval sequence rules out infinitely many intervals
before a bounded real time. -/
theorem lowerTimes_locallyFinite : LocallyFiniteTimes (Set.range κ.lowerTime) := by
  intro H
  obtain ⟨k, hk⟩ := κ.covers H
  apply ((Finset.range (k + 2)).finite_toSet.image κ.lowerTime).subset
  rintro t ⟨⟨n, rfl⟩, hn⟩
  refine ⟨n, ?_, rfl⟩
  simp only [Finset.mem_coe, Finset.mem_range]
  by_contra h
  obtain ⟨u, hu⟩ := κ.nonempty (k + 1)
  have hHu := κ.ordered (Nat.lt_succ_self k) hk hu
  have hul := κ.le_lowerTime (show k + 1 < n by omega) hu
  exact (not_lt_of_ge hn) (hHu.trans_le hul)

theorem signal_constantOff : ConstantOff κ.signal (Set.range κ.lowerTime) := by
  intro t u htu hfree
  obtain ⟨i, hi⟩ := κ.covers t
  obtain ⟨j, hj⟩ := κ.covers u
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (hfree _ ⟨j, rfl⟩ ⟨κ.le_lowerTime hij hi, κ.lowerTime_le hj⟩)
  · rw [κ.signal_on_interval hi, κ.signal_on_interval hj, hij]
  · exact False.elim ((not_lt_of_ge htu) (κ.ordered hij hj hi))

theorem signal_finitelyVariable : FinitelyVariable κ.signal :=
  ⟨Set.range κ.lowerTime, κ.lowerTimes_locallyFinite, κ.signal_constantOff⟩

end TimedStateSequence

theorem finitelyVariable_iff_has_presentation {AP : Type*} (w : Trace AP) :
    FinitelyVariable w ↔ ∃ κ : TimedStateSequence AP, κ.signal = w := by
  constructor
  · exact FinitelyVariable.exists_presentation
  · rintro ⟨κ, rfl⟩
    exact κ.signal_finitelyVariable

end
end Temporal
