module

public import TPTL.MaxLatencyCountermodels
public import TPTL.DefinitionalEncoding
public import TPTL.NonStrict

/-!
# Separation on valid, locally finite queues

Arrival and departure sequences enumerate actual events in chronological
order. Every arrival has a departure, no departure precedes its arrival,
and all event times are distinct. No bound on queue occupancy is imposed.
-/

@[expose] public section

namespace Temporal.TPTLQueues

open TwoBlockTime TwoBlockTime.Latency

noncomputable section

structure Queue where
  arrival : ℕ → Time
  departure : ℕ → Time
  arrival_strict : StrictMono arrival
  departure_strict : StrictMono departure
  distinct : ∀ n m, arrival n ≠ departure m
  causal : ∀ n, arrival n ≤ departure n
  locallyFinite : ∀ H : ℝ, ∃ N : ℕ, ∀ n, N ≤ n →
    H < (arrival n : ℝ) ∧ H < (departure n : ℝ)

def Queue.signal (Q : Queue) : Trace Phase.QueueAtom := fun t p =>
  match p with
  | .arrival => ∃ n, Q.arrival n = t
  | .departure => ∃ n, Q.departure n = t

def Queue.MaxLatency (Q : Queue) (δ : ℝ) : Prop :=
  ∀ n, (Q.departure n : ℝ) ≤ (Q.arrival n : ℝ) + δ

theorem periodic_arrival_mem {a d : ℕ} (ha : 0 < a) (p : Point a d) :
    Phase.QueueAtom.arrival ∈ Point.label p ↔
      ∃ n, arrivalPoint a d n ha = p := by
  constructor
  · intro h
    rcases p with ⟨k, p⟩
    cases p with
    | zero => simp [Point.label, Phase.label] at h
    | middle => simp [Point.label, Phase.label] at h
    | departures p => cases p <;> simp [Point.label, Phase.label] at h
    | arrivals p =>
        cases p with
        | gap => simp [Point.label, Phase.label] at h
        | event i =>
            refine ⟨k * a + i, ?_⟩
            have hdiv : (k * a + i) / a = k := by
              rw [Nat.mul_comm k a, Nat.mul_add_div ha, Nat.div_eq_of_lt i.isLt,
                Nat.add_zero]
            have hmod : (k * a + i) % a = i := by
              simp [Nat.add_mod, Nat.mod_eq_of_lt i.isLt]
            simp [arrivalPoint, hdiv, hmod]
  · rintro ⟨n, rfl⟩
    simp [Point.label, Phase.label, arrivalPoint]

theorem periodic_departure_mem {a d : ℕ} (hd : 0 < d) (p : Point a d) :
    Phase.QueueAtom.departure ∈ Point.label p ↔
      ∃ n, departurePoint a d n hd = p := by
  constructor
  · intro h
    rcases p with ⟨k, p⟩
    cases p with
    | zero => simp [Point.label, Phase.label] at h
    | middle => simp [Point.label, Phase.label] at h
    | arrivals p => cases p <;> simp [Point.label, Phase.label] at h
    | departures p =>
        cases p with
        | gap => simp [Point.label, Phase.label] at h
        | event i =>
            refine ⟨k * d + i, ?_⟩
            have hdiv : (k * d + i) / d = k := by
              rw [Nat.mul_comm k d, Nat.mul_add_div hd, Nat.div_eq_of_lt i.isLt,
                Nat.add_zero]
            have hmod : (k * d + i) % d = i := by
              simp [Nat.add_mod, Nat.mod_eq_of_lt i.isLt]
            simp [departurePoint, hdiv, hmod]
  · rintro ⟨n, rfl⟩
    simp [Point.label, Phase.label, departurePoint]

theorem periodic_causal {T : ℝ} (hT : 0 < T) {a d : ℕ}
    (ha : 0 < a) (hd : 0 < d) (hda : d ≤ a) (n : ℕ) :
    arrivalTime T hT a d n ha < departureTime T hT a d n hd := by
  apply (Point.before_iff_equivTime_lt hT _ _).mp
  apply (Point.before_iff _ _).mpr
  have hdiv : n / a ≤ n / d := Nat.div_le_div_left hda hd
  rcases hdiv.lt_or_eq with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, ?_⟩
    change Phase.coord (.arrivals (.event ⟨n % a, Nat.mod_lt n ha⟩) : Phase a d) <
      Phase.coord (.departures (.event ⟨n % d, Nat.mod_lt n hd⟩) : Phase a d)
    exact (Phase.arrivals_coord_lt_middle _).trans
      (Phase.middle_lt_departures_coord _)

theorem periodic_distinct {T : ℝ} (hT : 0 < T) {a d : ℕ}
    (ha : 0 < a) (hd : 0 < d) (n m : ℕ) :
    arrivalTime T hT a d n ha ≠ departureTime T hT a d m hd := by
  intro h
  have hp := (Point.equivTime T hT).injective h
  have := congrArg Point.phase hp
  simp [arrivalPoint, departurePoint] at this

theorem periodic_locallyFinite {T : ℝ} (hT : 0 < T) {a d : ℕ}
    (ha : 0 < a) (hd : 0 < d) (H : ℝ) :
    ∃ N : ℕ, ∀ n, N ≤ n →
      H < (arrivalTime T hT a d n ha : ℝ) ∧
      H < (departureTime T hT a d n hd : ℝ) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (H / T)
  refine ⟨M * (a + d), ?_⟩
  intro n hn
  have hMa : M * a ≤ n := (Nat.mul_le_mul_left M (Nat.le_add_right a d)).trans hn
  have hMd : M * d ≤ n := (Nat.mul_le_mul_left M (Nat.le_add_left d a)).trans hn
  have hdiva : M ≤ n / a := (Nat.le_div_iff_mul_le ha).mpr hMa
  have hdivd : M ≤ n / d := (Nat.le_div_iff_mul_le hd).mpr hMd
  have hMT : H < (M : ℝ) * T := (div_lt_iff₀ hT).mp hM
  have hA : (M : ℝ) ≤ (n / a : ℕ) := by exact_mod_cast hdiva
  have hD : (M : ℝ) ≤ (n / d : ℕ) := by exact_mod_cast hdivd
  have hphaseA := Phase.coord_nonneg (arrivalPoint a d n ha).phase
  have hphaseD := Phase.coord_nonneg (departurePoint a d n hd).phase
  change H < Point.stamp T (arrivalPoint a d n ha) ∧
    H < Point.stamp T (departurePoint a d n hd)
  dsimp [Point.stamp, Point.normalized, arrivalPoint, departurePoint] at *
  constructor <;> nlinarith

def periodicQueue (T : ℝ) (hT : 0 < T) (a d : ℕ)
    (ha : 0 < a) (hd : 0 < d) (hda : d ≤ a) : Queue where
  arrival n := arrivalTime T hT a d n ha
  departure n := departureTime T hT a d n hd
  arrival_strict := arrivalTime_strictMono hT ha
  departure_strict := departureTime_strictMono hT hd
  distinct := periodic_distinct hT ha hd
  causal n := (periodic_causal hT ha hd hda n).le
  locallyFinite := periodic_locallyFinite hT ha hd

theorem periodicQueue_signal (T : ℝ) (hT : 0 < T) (a d : ℕ)
    (ha : 0 < a) (hd : 0 < d) (hda : d ≤ a) :
    (periodicQueue T hT a d ha hd hda).signal = Point.trace T hT a d := by
  funext t
  ext e
  let p := (Point.equivTime T hT : Point a d ≃ Time).symm t
  have hAt : ∀ n, arrivalTime T hT a d n ha = t ↔ arrivalPoint a d n ha = p := by
    intro n
    exact (Point.equivTime T hT).eq_symm_apply.symm
  have hDt : ∀ n, departureTime T hT a d n hd = t ↔ departurePoint a d n hd = p := by
    intro n
    exact (Point.equivTime T hT).eq_symm_apply.symm
  cases e with
  | arrival =>
      change (∃ n, arrivalTime T hT a d n ha = t) ↔
        Phase.QueueAtom.arrival ∈ Point.label p
      simp only [hAt, periodic_arrival_mem ha]
  | departure =>
      change (∃ n, departureTime T hT a d n hd = t) ↔
        Phase.QueueAtom.departure ∈ Point.label p
      simp only [hDt, periodic_departure_mem hd]

theorem periodic_indistinguishable [DecidableEq Clock]
    (φ : TPTL Phase.QueueAtom Clock) :
    ∃ (T : ℝ) (hT : 0 < T) (a b : ℕ) (_ : 0 < a) (_ : a < b),
      T ≤ 1 ∧ (TPTL.Holds (Point.trace T hT a a) φ ↔
        TPTL.Holds (Point.trace T hT b a) φ) := by
  let ψ := TPTLMaxLatency.normalizeConstants φ
  obtain ⟨T, hT, hTle, hgrid⟩ := TPTLMaxLatency.exists_formula_grid ψ
    (TPTLMaxLatency.normalizeConstants_nonnegative φ)
  obtain ⟨a, b, ha, hab, hphase⟩ :=
    TPTLPhaseEF.exists_unequal_phase_ef (TPTLFullEF.Rank ψ)
  have htimed := TPTLTimedLift.phaseEF_to_timedEF hT hgrid hphase (fun _ : Unit => 0)
  have hstart : TPTLFullEF.EF (TPTLMaxLatency.MetricVocabulary ψ)
      (Point.trace T hT a a) (Point.trace T hT b a)
      (TPTLFullEF.Rank ψ) TPTLFullEF.initial := by
    convert htimed using 1 <;> ext i <;> cases i <;>
      simp [TPTLTimedLift.timedPosition, TPTLFullEF.initial,
        OrderEF.Position.diagonal, OrderEF.Position.map,
        Point.stamp, Point.normalized, Phase.coord]
  have hsame := TPTLFullEF.preserves_holds ψ
    (TPTLMaxLatency.usesOnly_metricVocabulary ψ) hstart le_rfl
  refine ⟨T, hT, a, b, ha, hab, hTle, ?_⟩
  simpa only [ψ, TPTLMaxLatency.holds_normalizeConstants] using hsame

theorem validQueue_countermodels [DecidableEq Clock]
    (φ : TPTL Phase.QueueAtom Clock) :
    ∃ K L : Queue, K.MaxLatency 1 ∧ ¬ L.MaxLatency 1 ∧
      (TPTL.Holds K.signal φ ↔ TPTL.Holds L.signal φ) := by
  obtain ⟨T, hT, a, b, ha, hab, hTle, hsame⟩ := periodic_indistinguishable φ
  let K := periodicQueue T hT a a ha ha le_rfl
  let L := periodicQueue T hT b a (by omega) ha hab.le
  refine ⟨K, L, ?_, ?_, ?_⟩
  · exact good_maxLatency_one hT hTle ha
  · exact TPTLMaxLatency.Latency.bad_not_maxLatency_one_of_lt hT ha hab
  · simpa only [K, L, periodicQueue_signal] using hsame

theorem not_defines_validQueues [DecidableEq Clock] :
    ¬ ∃ φ : TPTL Phase.QueueAtom Clock,
      ∀ Q : Queue, TPTL.Holds Q.signal φ ↔ Q.MaxLatency 1 := by
  rintro ⟨φ, hdefines⟩
  obtain ⟨K, L, hK, hL, hsame⟩ := validQueue_countermodels φ
  exact hL ((hdefines L).mp (hsame.mp ((hdefines K).mpr hK)))

theorem not_defines_under_tptl_encoding
    {AP Clock DefinitionClock : Type*} [DecidableEq Clock] [DecidableEq DefinitionClock]
    (θ : AP → TPTL Phase.QueueAtom DefinitionClock) :
    ¬ ∃ φ : TPTL AP Clock, ∀ Q : Queue,
      TPTL.Holds (TPTL.definedSignal θ Q.signal) φ ↔ Q.MaxLatency 1 := by
  rintro ⟨φ, hdefines⟩
  apply not_defines_validQueues (Clock := Sum Clock DefinitionClock)
  refine ⟨TPTL.expandDefinitions θ φ, ?_⟩
  intro Q
  exact (TPTL.holds_expandDefinitions θ Q.signal φ).trans (hdefines Q)

theorem not_defines_validQueues_nonStrict [DecidableEq Clock] :
    ¬ ∃ φ : TPTL Phase.QueueAtom Clock,
      ∀ Q : Queue, TPTL.NonStrictHolds Q.signal φ ↔ Q.MaxLatency 1 := by
  rintro ⟨φ, hdefines⟩
  apply not_defines_validQueues (Clock := Clock)
  refine ⟨TPTL.nonStrictToStrict φ, ?_⟩
  intro Q
  exact (TPTL.holds_nonStrictToStrict Q.signal φ).trans (hdefines Q)

theorem not_defines_under_nonStrict_tptl_encoding
    {AP Clock DefinitionClock : Type*} [DecidableEq Clock] [DecidableEq DefinitionClock]
    (θ : AP → TPTL Phase.QueueAtom DefinitionClock) :
    ¬ ∃ φ : TPTL AP Clock, ∀ Q : Queue,
      TPTL.NonStrictHolds (TPTL.nonStrictDefinedSignal θ Q.signal) φ ↔ Q.MaxLatency 1 := by
  rintro ⟨φ, hdefines⟩
  apply not_defines_under_tptl_encoding (Clock := Clock)
    (fun p => TPTL.nonStrictToStrict (θ p))
  refine ⟨TPTL.nonStrictToStrict φ, ?_⟩
  intro Q
  rw [← TPTL.nonStrictDefinedSignal_eq]
  exact (TPTL.holds_nonStrictToStrict _ φ).trans (hdefines Q)

end
end Temporal.TPTLQueues
