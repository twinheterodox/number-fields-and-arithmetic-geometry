module

public import MockCoefficients.FrameGrid

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Arcs Jet Wronskian Monodromy Minors UpperHalfPlane CongruenceSubgroup Module
open scoped Matrix MatrixGroups Modular ModularForm
variable {N w d k b r : ℕ}

theorem layer_grid (hN : 0 < N) (w k b r : ℕ) :
    ∃ grid : Fin (r+1) × Fin (length N k b) → ℍ → ℂ,
      ∀ f, Layers (Gamma N) w k b r f → restrictH f ∈ Submodule.span ℂ (Set.range grid) := by
  choose G hG using fun i : Fin (r+1) => scalar_grid hN (Nat.sub_le k (3*i.val)) b
  let grid (i : Fin (r+1) × Fin (length N k b)) (z : ℍ) := G i.1 i.2 z * line w z ^ i.1.val
  refine ⟨grid,fun f hf => ?_⟩
  induction hf with
  | add _ _ hu hv => exact Submodule.add_mem _ hu hv
  | @basis i l f hf hi he =>
    let u : Fin (r+1) := ⟨i,by omega⟩
    have hs : Scalar (Gamma N) (k-3*u.val) b f := by
      rw [show k-3*u.val = l by change k-3*i = l; omega]
      exact hf
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hG u f hs)
    have hh : restrictH (layer w i f) = ∑ j, c j • grid (u,j) := by
      funext z
      change restrictH f z * line w z ^ i = _
      rw [← hc]
      simp only [grid,u,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,mul_assoc]
    rw [hh]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self (u,j)))

theorem class_rank (hN : 0 < N) (hw : 0 < w)
    {I : Type} [Fintype I] {P : I → PowerSeries ℂ} {E : PowerSeries ℂ} (hE : E ≠ 0)
    (h : ∀ i, Class (Gamma N) w d k b r (E * P i)) (Y : ℕ) :
    finrank ℂ (rowSpan Y P) ≤ (r+1)*length N k b := by
  unfold Class at h
  choose F hf he using h
  obtain ⟨grid,hg⟩ := layer_grid hN w k b r
  simpa only [Fintype.card_prod,Fintype.card_fin] using
    rank_bound (Y := Y) (F := fun i => restrictH (F i)) hw hE he grid (fun i => hg _ (hf i))

end FrameSpan
end MockCoefficients
