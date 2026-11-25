module

public import TPTL.IntervalSeparation

/-!
# Cumulative counts and ranked event timestamps

A `Queue` enumerates arrivals and departures separately.
`Queue.maxLatency_iff_counts` shows that the per-packet condition
`Queue.MaxLatency` is equivalent to the cumulative-count condition
`a(t) ≤ d(t + δ)` for every time `t`, and the TPTL separations are restated
with that condition.
-/

@[expose] public section

namespace Temporal.TPTLQueues

noncomputable section

def sequenceCount (f : ℕ → Time)
    (hf : ∀ t : Time, ∃ n, t < f n) (t : Time) : ℕ := Nat.find (hf t)

private theorem lt_sequenceCount_iff (f : ℕ → Time) (hs : StrictMono f)
    (hf : ∀ t : Time, ∃ n, t < f n) (t : Time) (n : ℕ) :
    n < sequenceCount f hf t ↔ f n ≤ t := by
  constructor
  · intro hn
    exact le_of_not_gt (Nat.find_min (hf t) hn)
  · intro hn
    by_contra h
    have hle : sequenceCount f hf t ≤ n := Nat.le_of_not_gt h
    have hupper := Nat.find_spec (hf t)
    have hmono := hs.monotone hle
    exact (not_lt_of_ge hn) (hupper.trans_le hmono)

def Queue.arrivalCount (Q : Queue) (t : Time) : ℕ :=
  sequenceCount Q.arrival (fun u => by
    obtain ⟨N, hN⟩ := Q.locallyFinite u
    exact ⟨N, (hN N le_rfl).1⟩) t

def Queue.departureCount (Q : Queue) (t : Time) : ℕ :=
  sequenceCount Q.departure (fun u => by
    obtain ⟨N, hN⟩ := Q.locallyFinite u
    exact ⟨N, (hN N le_rfl).2⟩) t

theorem Queue.lt_arrivalCount_iff (Q : Queue) (t : Time) (n : ℕ) :
    n < Q.arrivalCount t ↔ Q.arrival n ≤ t :=
  lt_sequenceCount_iff _ Q.arrival_strict _ t n

theorem Queue.lt_departureCount_iff (Q : Queue) (t : Time) (n : ℕ) :
    n < Q.departureCount t ↔ Q.departure n ≤ t :=
  lt_sequenceCount_iff _ Q.departure_strict _ t n

/-- The indices counted at time `t` are precisely `0,...,count(t)-1`. -/
theorem Queue.arrival_indices (Q : Queue) (t : Time) :
    {n | Q.arrival n ≤ t} = {n | n < Q.arrivalCount t} := by
  ext n
  exact (Q.lt_arrivalCount_iff t n).symm

theorem Queue.departure_indices (Q : Queue) (t : Time) :
    {n | Q.departure n ≤ t} = {n | n < Q.departureCount t} := by
  ext n
  exact (Q.lt_departureCount_iff t n).symm

theorem Queue.count_valid (Q : Queue) (t : Time) :
    Q.departureCount t ≤ Q.arrivalCount t := by
  by_contra h
  have hn : Q.arrivalCount t < Q.departureCount t := Nat.lt_of_not_ge h
  have hd := (Q.lt_departureCount_iff t _).mp hn
  have ha := (Q.lt_arrivalCount_iff t _).mpr ((Q.causal _).trans hd)
  exact (Nat.lt_irrefl _) ha

theorem Queue.maxLatency_iff_counts (Q : Queue) {δ : ℝ} (hδ : 0 ≤ δ) :
    Q.MaxLatency δ ↔
      ∀ t : Time, Q.arrivalCount t ≤
        Q.departureCount ⟨(t : ℝ) + δ, add_nonneg t.property hδ⟩ := by
  constructor
  · intro h t
    by_contra hcount
    let n := Q.departureCount ⟨(t : ℝ) + δ, add_nonneg t.property hδ⟩
    have hn : n < Q.arrivalCount t := Nat.lt_of_not_ge hcount
    have harr := (Q.lt_arrivalCount_iff t n).mp hn
    have hd : Q.departure n ≤
        (⟨(t : ℝ) + δ, add_nonneg t.property hδ⟩ : Time) := by
      change (Q.departure n : ℝ) ≤ (t : ℝ) + δ
      have harrR : (Q.arrival n : ℝ) ≤ (t : ℝ) := harr
      linarith [h n]
    have := (Q.lt_departureCount_iff _ n).mpr hd
    exact (Nat.lt_irrefl n) this
  · intro h n
    let t := Q.arrival n
    let u : Time := ⟨(t : ℝ) + δ, add_nonneg t.property hδ⟩
    have hn : n < Q.arrivalCount t := (Q.lt_arrivalCount_iff t n).mpr le_rfl
    have hdu : n < Q.departureCount u := hn.trans_le (h t)
    exact (Q.lt_departureCount_iff u n).mp hdu

theorem not_defines_cumulative_maxLatency_of_pos [DecidableEq Clock]
    {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ φ : TPTL TwoBlockTime.Phase.QueueAtom Clock,
      ∀ Q : Queue, TPTL.Holds Q.signal φ ↔
        ∀ t : Time, Q.arrivalCount t ≤
          Q.departureCount ⟨(t : ℝ) + δ, add_nonneg t.property hδ.le⟩ := by
  rintro ⟨φ, hφ⟩
  apply not_defines_validQueues_of_pos (Clock := Clock) hδ
  exact ⟨φ, fun Q => (hφ Q).trans (Q.maxLatency_iff_counts hδ.le).symm⟩

theorem not_defines_cumulative_maxLatency_nonStrict_of_pos [DecidableEq Clock]
    {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ φ : TPTL TwoBlockTime.Phase.QueueAtom Clock,
      ∀ Q : Queue, TPTL.NonStrictHolds Q.signal φ ↔
        ∀ t : Time, Q.arrivalCount t ≤
          Q.departureCount ⟨(t : ℝ) + δ, add_nonneg t.property hδ.le⟩ := by
  rintro ⟨φ, hφ⟩
  apply not_defines_validQueues_nonStrict_of_pos (Clock := Clock) hδ
  exact ⟨φ, fun Q => (hφ Q).trans (Q.maxLatency_iff_counts hδ.le).symm⟩

end
end Temporal.TPTLQueues
