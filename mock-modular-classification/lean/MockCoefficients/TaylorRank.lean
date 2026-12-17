module

public import MockCoefficients.TaylorScale

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function Matrix Module
open scoped Classical

open PowerSeries Monodromy
variable {I K : Type} [Fintype I] [Field K] {Y D q e k : ℕ}

def rowSpan (Y : ℕ) (P : I → PowerSeries K) :=
  Submodule.span K (Set.range (cut Y ∘ P))

theorem cut_onto (Y : ℕ) (x : Fin (Y+1) → K) : ∃ f, cut Y f = x := by
  refine ⟨PowerSeries.mk (fun n => if hn : n < Y+1 then x ⟨n,hn⟩ else 0),?_⟩
  funext n
  rw [cut,coeff_mk,dite_eq_left n.isLt]

theorem rank_approximation {P F : I → PowerSeries K}
    (hr : finrank K (rowSpan Y P) + k ≤ Fintype.card I)
    (h : ∀ i, ∃ R, Cleared Y 1 R ∧
      cut Y ((D:K) • F i - (q:K)^e • R) = cut Y (P i)) :
    Approximation F Y D q e k := by
  let S := rowSpan Y P
  let b := Module.finBasis K S
  choose W hW using (fun i => cut_onto Y (b i).val)
  refine ⟨finrank K S,W,hr,fun i => ?_⟩
  obtain ⟨R,hR,he⟩ := h i
  refine ⟨R,hR,?_⟩
  have hS : cut Y (P i) ∈ S := Submodule.subset_span ⟨i,rfl⟩
  have hb : cut Y ∘ W = S.subtype ∘ b := funext hW
  rw [he,hb,Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top,
    Submodule.range_subtype]
  exact hS

end Minors
end MockCoefficients
