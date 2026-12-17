module

public import MockCoefficients.FrameInterpolation

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Arcs Jet Wronskian Monodromy UpperHalfPlane CongruenceSubgroup Module
open scoped Matrix MatrixGroups Modular ModularForm
variable {N b k K : ℕ}

theorem pad_grid {I : Type} [Fintype I] {n : ℕ} (h : Fintype.card I ≤ n) (g : I → ℍ → ℂ) :
    ∃ grid : Fin n → ℍ → ℂ, Set.range g ⊆ Set.range grid := by
  let a : I ↪ Fin n := (Fintype.equivFin I).toEmbedding.trans (Fin.castLEEmb h)
  refine ⟨Function.extend a g 0,?_⟩
  rintro _ ⟨i,rfl⟩
  exact ⟨a i,a.injective.extend_apply _ _ _⟩

theorem scalar_grid (hN : 0 < N) (hk : k ≤ K) (b : ℕ) :
    ∃ grid : Fin (length N K b) → ℍ → ℂ,
      ∀ f, Scalar (Gamma N) k b f → restrictH f ∈ Submodule.span ℂ (Set.range grid) := by
  let S := {f : ℂ → ℂ // Scalar (Gamma N) k b f}
  let u (f : S) := jetsAt N K b f.val
  obtain ⟨T,a,_,hs,hl⟩ := exists_linearIndependent' ℂ u
  let _ : Finite T := hl.finite
  let _ : Fintype T := Fintype.ofFinite _
  have ht : Fintype.card T ≤ length N K b := by simpa using hl.fintype_card_le_finrank
  obtain ⟨grid,hgrid⟩ := pad_grid ht (fun i => restrictH (a i).val)
  refine ⟨grid,fun f hf => ?_⟩
  have he : jetsAt N K b f ∈ Submodule.span ℂ (Set.range (u ∘ a)) := by
    rw [hs]
    exact Submodule.subset_span ⟨⟨f,hf⟩,rfl⟩
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp he
  apply Submodule.span_mono hgrid
  exact (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
    ⟨c,interpolate hN hk hf (a := fun i => (a i).val) (fun i => (a i).property) c hc⟩

end FrameSpan
end MockCoefficients
