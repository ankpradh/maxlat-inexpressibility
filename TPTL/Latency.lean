module

public import TPTL.PeriodicTraces

/-!
# Arrival and departure times in the periodic countermodels
-/

@[expose] public section

namespace Temporal.TwoBlockTime

open Temporal
noncomputable section

namespace Point

def start (a d : ℕ) : Point a d := ⟨0, .zero⟩

@[simp] theorem equivTime_start {T : ℝ} (hT : 0 < T) (a d : ℕ) :
    equivTime T hT (start a d) = (0 : Time) := by
  apply Subtype.ext
  simp [start, equivTime, stamp, normalized, Phase.coord]


end Point

namespace Latency

open Point Phase

def arrivalPoint (a d n : ℕ) (ha : 0 < a) : Point a d :=
  ⟨n / a, .arrivals (.event ⟨n % a, Nat.mod_lt n ha⟩)⟩

def departurePoint (a d n : ℕ) (hd : 0 < d) : Point a d :=
  ⟨n / d, .departures (.event ⟨n % d, Nat.mod_lt n hd⟩)⟩

def arrivalTime (T : ℝ) (hT : 0 < T) (a d n : ℕ) (ha : 0 < a) : Time :=
  Point.equivTime T hT (arrivalPoint a d n ha)

def departureTime (T : ℝ) (hT : 0 < T) (a d n : ℕ) (hd : 0 < d) : Time :=
  Point.equivTime T hT (departurePoint a d n hd)

def RankMaxLatency (T : ℝ) (hT : 0 < T) (a d : ℕ)
    (ha : 0 < a) (hd : 0 < d) (bound : ℝ) : Prop :=
  ∀ n, (departureTime T hT a d n hd : ℝ) ≤
    (arrivalTime T hT a d n ha : ℝ) + bound

theorem rank_period_or_offset {n m a : ℕ} (ha : 0 < a) (hnm : n < m) :
    n / a < m / a ∨ (n / a = m / a ∧ n % a < m % a) := by
  have hdiv : n / a ≤ m / a := Nat.div_le_div_right hnm.le
  rcases hdiv.lt_or_eq with h | h
  · exact Or.inl h
  · right
    refine ⟨h, ?_⟩
    have hn := Nat.div_add_mod n a
    have hm := Nat.div_add_mod m a
    rw [h] at hn
    omega

theorem arrivalPoint_before {n m : ℕ} (ha : 0 < a) (hnm : n < m) :
    Point.before (arrivalPoint a d n ha) (arrivalPoint a d m ha) := by
  apply (Point.before_iff _ _).mpr
  rcases rank_period_or_offset ha hnm with h | ⟨hperiod, hoff⟩
  · exact Or.inl h
  · right
    refine ⟨hperiod, ?_⟩
    apply (Phase.arrival_before_iff (d := d)).mpr
    exact hoff

theorem departurePoint_before {n m : ℕ} (hd : 0 < d) (hnm : n < m) :
    Point.before (departurePoint a d n hd) (departurePoint a d m hd) := by
  apply (Point.before_iff _ _).mpr
  rcases rank_period_or_offset hd hnm with h | ⟨hperiod, hoff⟩
  · exact Or.inl h
  · right
    refine ⟨hperiod, ?_⟩
    apply (Phase.departure_before_iff (a := a)).mpr
    exact hoff

theorem arrivalTime_strictMono {T : ℝ} (hT : 0 < T) (ha : 0 < a) :
    StrictMono (arrivalTime T hT a d · ha) := by
  intro n m hnm
  exact (Point.before_iff_equivTime_lt hT _ _).mp
    (arrivalPoint_before ha hnm)

theorem departureTime_strictMono {T : ℝ} (hT : 0 < T) (hd : 0 < d) :
    StrictMono (departureTime T hT a d · hd) := by
  intro n m hnm
  exact (Point.before_iff_equivTime_lt hT _ _).mp
    (departurePoint_before hd hnm)

theorem arrival_occurs {T : ℝ} (hT : 0 < T) (ha : 0 < a) (n : ℕ) :
    QueueAtom.arrival ∈ Point.trace T hT a d (arrivalTime T hT a d n ha) := by
  simp [arrivalTime, arrivalPoint, Point.trace_at_point, Point.label, Phase.label]

theorem departure_occurs {T : ℝ} (hT : 0 < T) (hd : 0 < d) (n : ℕ) :
    QueueAtom.departure ∈ Point.trace T hT a d (departureTime T hT a d n hd) := by
  simp [departureTime, departurePoint, Point.trace_at_point, Point.label, Phase.label]

theorem good_maxLatency_one {T : ℝ} (hT : 0 < T) (hTle : T ≤ 1)
    (hN : 0 < N) : RankMaxLatency T hT N N hN hN 1 := by
  intro n
  change Point.stamp T (departurePoint N N n hN) ≤
    Point.stamp T (arrivalPoint N N n hN) + 1
  simp only [Point.stamp, Point.normalized, departurePoint, arrivalPoint,
    Phase.coord, DenseBlock.Point.coord]
  nlinarith

theorem bad_not_maxLatency_one {T : ℝ} (hT : 0 < T) (hN : 0 < N) :
    ¬ RankMaxLatency T hT (N + 1) N (by omega) hN 1 := by
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / T + 1)
  let n := N * (N + 1) * M
  intro hmax
  have h := hmax n
  change Point.stamp T (departurePoint (N + 1) N n hN) ≤
    Point.stamp T (arrivalPoint (N + 1) N n (by omega)) + 1 at h
  have hdepPhase : 0 < Phase.coord
      (departurePoint (N + 1) N n hN).phase := by
    simp [departurePoint, Phase.coord, DenseBlock.Point.coord]
    positivity
  have harrPhase : Phase.coord
      (arrivalPoint (N + 1) N n (by omega)).phase < 1 :=
    Phase.coord_lt_one _
  have hdivD : n / N = (N + 1) * M := by
    dsimp [n]
    simpa [Nat.mul_assoc] using Nat.mul_div_right ((N + 1) * M) hN
  have hdivA : n / (N + 1) = N * M := by
    dsimp [n]
    calc
      N * (N + 1) * M / (N + 1) = (N * M) * (N + 1) / (N + 1) := by
        congr 1
        ac_rfl
      _ = N * M := Nat.mul_div_left _ (by omega)
  have hdepLower : ((n / N : ℕ) : ℝ) * T <
      Point.stamp T (departurePoint (N + 1) N n hN) := by
    dsimp [Point.stamp, Point.normalized, departurePoint]
    apply mul_lt_mul_of_pos_right _ hT
    apply lt_add_of_pos_right
    simpa [departurePoint] using hdepPhase
  have harrUpper : Point.stamp T (arrivalPoint (N + 1) N n (by omega)) <
      (((n / (N + 1) : ℕ) : ℝ) + 1) * T := by
    dsimp [Point.stamp, Point.normalized, arrivalPoint]
    apply mul_lt_mul_of_pos_right _ hT
    have hp : Phase.coord
        (arrivalPoint (N + 1) N n (by omega)).phase < 1 := harrPhase
    simpa [arrivalPoint, add_comm] using
      add_lt_add_left hp ((n / (N + 1) : ℕ) : ℝ)
  have hrecip : (1 / T) * T = 1 := by field_simp
  have hMR : 1 / T + 1 < (M : ℝ) := by exact_mod_cast hM
  rw [hdivD] at hdepLower
  rw [hdivA] at harrUpper
  push_cast at hdepLower harrUpper hMR
  nlinarith


end Latency
end
end Temporal.TwoBlockTime
