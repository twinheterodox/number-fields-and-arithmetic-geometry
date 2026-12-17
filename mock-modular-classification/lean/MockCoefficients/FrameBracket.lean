module

public import MockCoefficients.FrameClass

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Arcs Jet Wronskian Monodromy UpperHalfPlane CongruenceSubgroup PowerSeries
open scoped Matrix MatrixGroups Modular ModularForm
variable {Γ : Subgroup Change} {w : ℕ} {f g : ℂ → ℂ} {A B : PowerSeries ℂ}

def bracket (w : ℕ) (f g : ℂ → ℂ) (z : ℂ) :=
  f z * delta w g z - g z * delta w f z

theorem Scalar.bracket (hf : Scalar Γ 2 0 f) (hg : Scalar Γ 2 0 g) (w : ℕ) :
    Scalar Γ 6 0 (FrameSpan.bracket w f g) := by
  refine ⟨(hf.toGrowth.mul (hg.toGrowth.delta w)).sub (hg.toGrowth.mul (hf.toGrowth.delta w)),
    fun p hp z => ?_⟩
  rw [FrameSpan.bracket,FrameSpan.bracket,hf.transform p hp,hg.transform p hp,
    hf.delta_transform w hp,hg.delta_transform w hp]
  push_cast
  ring

theorem Class.wr (hw : 0 < w) (hA : Class Γ w 0 2 0 0 A) (hB : Class Γ w 0 2 0 0 B) :
    Class Γ w 0 6 0 0 (FrameSpan.wr A B) := by
  obtain ⟨F,hf,he⟩ := hA
  obtain ⟨G,hg,hd⟩ := hB
  exact Class.of_scalar (hf.scalar.bracket hg.scalar w) ((he.mul (hd.euler hw)).sub
    (hd.mul (he.euler hw)))

theorem P_class (hw : 0 < w) {q : ℕ} (hq : 0 < q) (hΓ : Γ ≤ Gamma (4*q^2*w)) :
    Class Γ w 0 2 0 0 P := by
  rw [← moved_zero q P]
  exact .of_scalar (moved_den_scalar hw hq 0 hΓ) (moved_P hw _ _)

theorem Q_class (hw : 0 < w) {q : ℕ} (hq : 0 < q) (hΓ : Γ ≤ Gamma (4*q^2*w)) :
    Class Γ w 0 2 0 0 Q := by
  rw [← moved_zero q Q]
  exact .of_scalar (moved_num_scalar hw hq 0 hΓ) (moved_Q hw _ _)

end FrameSpan
end MockCoefficients
