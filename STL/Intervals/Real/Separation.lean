module

public import STL.Intervals.Real.CounterArithmetic
public import STL.Intervals.Real.RationalUniform
public import STL.Intervals.Real.RealEndpoints

/-!
# Real-interval separation on strict finite words

Uniform rational-endpoint countermodels transfer to arbitrary nonnegative
real endpoints by linear quantifier elimination. This includes
incommensurable endpoints, punctual intervals, and unbounded modalities.
-/

@[expose] public section

namespace STL.RealIntervals

noncomputable section

theorem Expr.real_countermodels (φ : Expr (Fin n)) (θ : Fin n → ℝ)
    (hθ : ∀ i, 0 ≤ θ i) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ N : ℕ, ∃ a d a' d' : Fin N → ℝ,
      CounterSchedules (φ.toFormula θ) Δ a d a' d' := by
  obtain ⟨N, hN⟩ := φ.uniform_rational_countermodels
  have hrat : ∀ v : Fin (n + 1) → ℚ,
      (counterStatement φ N).Holds (fun i => (v i : ℝ)) := by
    intro v
    apply (counterStatement_correct φ N _).mpr
    intro hv hδ
    exact hN (fun i => v i.succ) (fun i => by exact_mod_cast hv i) (v 0 : ℝ) hδ
  have hreal := Common.LinearArithmetic.forall_rat_implies_forall_real (counterStatement φ N) hrat
  have h := (counterStatement_correct φ N (Fin.cons Δ θ)).mp (hreal _) hθ hΔ
  exact ⟨N, h⟩

/-- One strict finite pair separates latency and preserves truth under every
until convention. Both words finish before `3 * Δ`. -/
theorem countermodels (φ : STL.Formula) (hφ : UsesIntervals φ) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ K L : STL.Word, STL.StrictValid K ∧ STL.StrictValid L ∧
      STL.EveryArrivalDeparts K ∧ STL.EveryArrivalDeparts L ∧
      (∀ e ∈ K, e.1 < 3 * Δ) ∧ (∀ e ∈ L, e.1 < 3 * Δ) ∧
      STL.MaximumLatency Δ K ∧ ¬ STL.MaximumLatency Δ L ∧
      ∀ c : STL.UntilConvention, (STL.sat c (STL.signal K) φ 0 ↔ STL.sat c (STL.signal L) φ 0) := by
  obtain ⟨n, F, θ, hθ, hF⟩ := finite_template φ hφ
  obtain ⟨N, a, d, a', d', hK, hL, hbK, hbL, hg, hbad, heq⟩ := F.real_countermodels θ hθ hΔ
  rw [hF] at heq
  exact ⟨STL.WordSchedules.word a d, STL.WordSchedules.word a' d',
    hK.strictValid, hL.strictValid, hbK.all_depart hΔ, hbL.all_depart hΔ,
    hbK.events, hbL.events, (hK.latency_iff Δ).mpr hg,
    fun h => hbad ((hL.latency_iff Δ).mp h), heq⟩

/-- No real-interval STL formula defines maximum latency on strict words. -/
theorem not_defines_maximumLatency_of_pos (c : STL.UntilConvention)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    ¬ ∃ φ : STL.Formula, UsesIntervals φ ∧ STL.ExpressesOnStrictWords c Δ φ := by
  rintro ⟨φ, hI, hφ⟩
  obtain ⟨K, L, hK, hL, _, _, _, _, hg, hb, heq⟩ := countermodels φ hI hΔ
  exact hb ((hφ L hL).mp ((heq c).mp ((hφ K hK).mpr hg)))

theorem not_defines_maximumLatency_on_fixed_window_of_pos (c : STL.UntilConvention)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    ¬ ∃ φ : STL.Formula, UsesIntervals φ ∧
      ∀ w : STL.Word, STL.StrictValid w → STL.EveryArrivalDeparts w →
        (∀ e ∈ w, e.1 < 3 * Δ) →
        (STL.sat c (STL.signal w) φ 0 ↔ STL.MaximumLatency Δ w) := by
  rintro ⟨φ, hI, hφ⟩
  obtain ⟨K, L, hK, hL, hdK, hdL, htK, htL, hg, hb, heq⟩ := countermodels φ hI hΔ
  exact hb ((hφ L hL hdL htL).mp ((heq c).mp ((hφ K hK hdK htK).mpr hg)))

end

end STL.RealIntervals
