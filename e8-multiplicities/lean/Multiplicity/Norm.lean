module

public import Multiplicity.Trace

@[expose] public section
noncomputable section
namespace Multiplicity

theorem NormExpansion.matching {c : ℕ} {l u : ℝ} (e : NormExpansion c l u) :
    l / c = u := by
  refine (congrArg (fun x => x / (c : ℝ)) e.ordinary).trans (Eq.trans ?_ e.twisted.symm)
  rw [e.upstairs.cancel, e.downstairs.cancel, add_zero, add_zero]
  simp_rw [e.flag]

end Multiplicity
