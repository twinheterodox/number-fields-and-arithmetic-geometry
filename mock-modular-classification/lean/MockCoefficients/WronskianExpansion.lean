module

public import MockCoefficients.WronskianClearing
public import MockCoefficients.TaylorGeometry

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Arcs Jet Monodromy Minors UpperHalfPlane CongruenceSubgroup
open scoped Matrix MatrixGroups Modular ModularForm
variable {r m s w d L a b n j : ℕ} {K : Type} [Field K] {Γ : Subgroup Change}
variable {H : ℂ → ℂ} {σ : K →+* ℂ} {f : PowerSeries K}

theorem panel_mark (hj : j ≤ m) (H : ℂ → ℂ) (w d a b s n L : ℕ) (z : ℍ) :
    weightValue w a b s n L (d*(m-j)) z * (Periodic.qParam w z ^ d * H z)^j =
      commonParam w z ^ (2*(d*m)) * panel H a b j s n L z := by
  have he : jacobiTheta z ^ 4 = denFun z := by rw [denFun,thetaSquare,← pow_mul]
  have hq : Periodic.qParam w z ^ (d*m) =
      Periodic.qParam w z ^ (d*(m-j)) * Periodic.qParam w z ^ (d*j) := by
    rw [← pow_add,← Nat.mul_add,Nat.sub_add_cancel hj]
  rw [pow_mul (commonParam w z),common_width,hq,panel,twistPart,weightValue,he,
    mul_pow (Periodic.qParam w z ^ d),← pow_mul (Periodic.qParam w z)]
  change numFun z ^ n * _ * _ * _ * _ = _
  ring

def windows (H : ℂ → ℂ) (r m L : ℕ) (i : Window r m × Fin (L+1)) :=
  panel H (baseIndex i.1) (slopeIndex i.1) (heightIndex i.1) (r*(4*m)) i.2.val L

theorem windows_expand (hw : w ≠ 0) (hf : FourierAt w d H (fun n => σ (PowerSeries.coeff n f)))
    (i : Window r m × Fin (L+1)) :
    Expands σ (commonParam w)
      (auxRows hw baseIndex slopeIndex heightIndex (r*(4*m)) d (4*m) L f i)
      (fun z => commonParam w z ^ (2*(d*(4*m))) * windows H r m L i z) := by
  intro z
  dsimp only [windows]
  rw [← panel_mark (height_bound i.1)]
  exact aux_expands hf hw (baseIndex i.1) (slopeIndex i.1) (r*(4*m)) i.2.val L (4*m) (heightIndex i.1) z

theorem windows_independent (H : ℂ → ℂ) (hΓ : Γ ≤ Gamma 4)
    (h : ∀ z ∈ regularPoints, IndependentAt Γ (periods thetaSquare thetaCoord) H z)
    (r m L : ℕ) : LinearIndependent ℂ (windows H r m L) := by
  apply orbit_independent (m := L+1) (window_injective r m) hΓ h
    (overall_ne 1 0 (4*m) (r*(4*m)) L)
  intro i z hz
  have he := aux_identity 1 0 (baseIndex i.1) (slope_bound i.1)
    (Nat.le_of_lt_succ i.2.isLt) (height_bound i.1) H z hz
  rw [panel_mark (height_bound i.1)] at he
  simpa only [Nat.zero_mul,Nat.mul_zero,pow_zero,one_mul,windows,terms,parameterPowers] using he

end Wronskian
end MockCoefficients
