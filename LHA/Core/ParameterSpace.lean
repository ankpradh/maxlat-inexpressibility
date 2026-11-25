module

public import LHA.Core.PairedAntichain
public import Mathlib.Topology.MetricSpace.Pseudo.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! # The open parameter cube and its arrival prefixes -/

@[expose] public section

namespace LHA.Core

open LHA.Words
noncomputable section

def parameterCube (m : ℕ) : Set (Fin m → ℝ) :=
  Set.pi Set.univ fun _ => Set.Ioo (-1) 1

theorem mem_parameterCube_iff {m : ℕ} {p : Fin m → ℝ} :
    p ∈ parameterCube m ↔ OpenParameterCube p := by
  simp [parameterCube, OpenParameterCube]

theorem parameterCube_open (m : ℕ) : IsOpen (parameterCube m) := by
  apply isOpen_set_pi Set.finite_univ
  intro i _
  exact isOpen_Ioo

theorem parameterCube_nonempty (m : ℕ) : (parameterCube m).Nonempty := by
  refine ⟨0, ?_⟩
  rw [mem_parameterCube_iff]
  intro i
  norm_num

def cubePrefix {m : ℕ} (p : parameterCube m) :
    WindowPrefix (Fintype.card (PairIndex m) + 1)
      (pairedEndTime m) (pairedLatency m) :=
  pairedPrefix p.1 (mem_parameterCube_iff.mp p.2)


end
end LHA.Core
