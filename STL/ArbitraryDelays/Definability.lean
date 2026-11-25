module

public import STL.ArbitraryDelays.Soundness
public import STL.ArbitraryDelays.Completeness
public import STL.UntilTranslation
public import STL.StrictWords
public import STL.ArbitraryDelays.ClosedCorrectness

/-!
# Maximum-latency definability with arbitrary delay sets

On valid finite words with strict timestamps, a formula using arbitrary sets
of delays defines maximum latency. A separate formula is supplied for each
until convention. The construction uses dense code classes and parity
reconstruction, and it does not extend to simultaneous event occurrences.
-/

@[expose] public section

namespace STL

noncomputable section

open DelayCoding ArbitraryDelayEncoding

theorem latencyFormula_correct {Δ : ℝ} (hΔ : 0 ≤ Δ) (w : Word) (hw : StrictValid w) :
    sat .halfOpen (signal w) (latencyFormula wordCoding Δ) 0 ↔ MaximumLatency Δ w :=
  ⟨latencyFormula_sound wordCoding hΔ hw, latencyFormula_complete wordCoding hΔ hw⟩

theorem exists_STL_defines_maximumLatency_halfOpen (Δ : ℝ) (hΔ : 0 ≤ Δ) :
    ∃ φ : Formula, ExpressesOnStrictWords .halfOpen Δ φ := by
  exact ⟨latencyFormula wordCoding Δ, latencyFormula_correct hΔ⟩

/-- The encoding for the `strict` until convention, as an `STL.Formula`. -/
def strictLatencyFormula (Δ : ℝ) : Formula :=
  UntilTranslation.halfOpenToStrict (latencyFormula wordCoding Δ)

theorem strictLatencyFormula_correct {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (w : Word) (hw : StrictValid w) :
    sat .strict (signal w) (strictLatencyFormula Δ) 0 ↔ MaximumLatency Δ w :=
  (UntilTranslation.halfOpenToStrict_correct _ _ 0 (by norm_num)).trans
    (latencyFormula_correct hΔ w hw)

theorem exists_STL_defines_maximumLatency_strict (Δ : ℝ) (hΔ : 0 ≤ Δ) :
    ∃ φ : Formula, ExpressesOnStrictWords .strict Δ φ := by
  exact ⟨strictLatencyFormula Δ, strictLatencyFormula_correct hΔ⟩

/-- One explicit encoding for each `UntilConvention`. -/
def latencyFormulaFor (c : UntilConvention) (Δ : ℝ) : Formula :=
  match c with
  | .strict => strictLatencyFormula Δ
  | .halfOpen => latencyFormula wordCoding Δ
  | .closed => closedLatencyFormula Δ

theorem latencyFormulaFor_correct (c : UntilConvention) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (w : Word) (hw : StrictValid w) :
    sat c (signal w) (latencyFormulaFor c Δ) 0 ↔ MaximumLatency Δ w := by
  cases c with
  | strict => exact strictLatencyFormula_correct hΔ w hw
  | halfOpen => exact latencyFormula_correct hΔ w hw
  | closed => exact closedLatencyFormula_correct hΔ w hw

theorem exists_STL_defines_maximumLatency_all_conventions (c : UntilConvention)
    (Δ : ℝ) (hΔ : 0 ≤ Δ) : ∃ φ : Formula, ExpressesOnStrictWords c Δ φ :=
  ⟨latencyFormulaFor c Δ, latencyFormulaFor_correct c hΔ⟩

end

end STL
