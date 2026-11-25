module

public import TPTL.Semantics

/-! # Clock comparisons occurring in a TPTL formula -/

@[expose] public section

namespace Temporal.ClockVocabulary

open Temporal

def FormulaClockAtoms : TPTL AP Clock → List (Clock × ClockCmp × ℚ)
  | .atom _ => []
  | .clock x op c => [(x, op, c)]
  | .neg φ => FormulaClockAtoms φ
  | .and φ ψ => FormulaClockAtoms φ ++ FormulaClockAtoms ψ
  | .reset _ φ => FormulaClockAtoms φ
  | .until φ ψ => FormulaClockAtoms φ ++ FormulaClockAtoms ψ


end Temporal.ClockVocabulary
