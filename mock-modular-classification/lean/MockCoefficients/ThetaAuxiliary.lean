module

public import MockCoefficients.ThetaFactor

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Monodromy
open Polynomial Finset Function
open scoped Classical

open Arcs Jet CongruenceSubgroup
open OAI.NumberTheory.Transcendence.MumfordTate.CForms
open scoped Matrix MatrixGroups Modular ModularForm

variable {M r : ℕ} {Γ : Subgroup Change} {A : Change → TensorIndex r → ℂ}

open Minors UpperHalfPlane
variable {w m s d L a b j n : ℕ} {K : Type} [Field K]

def overall (w d m s L : ℕ) (z : ℍ) :=
  (jacobiTheta z ^ 4)^L * wValue z ^ s * Periodic.qParam w z ^ (d*m)

theorem overall_ne (w d m s L : ℕ) (z : ℍ) (hz : z ∈ regularPoints) :
    overall w d m s L z ≠ 0 := by
  have hθ : jacobiTheta z ≠ 0 := fun he => hz.1 (by simp [thetaSquare,he])
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hθ))
    (pow_ne_zero _ (w_nonzero z hz))) (pow_ne_zero _ (Periodic.qParam_ne_zero _))

theorem aux_identity (w d a : ℕ) (hb : b ≤ s) (hn : n ≤ L) (hj : j ≤ m)
    (H : ℂ → ℂ) (z : ℍ) (hz : z ∈ regularPoints) :
    weightValue w a b s n L (d*(m-j)) z * (Periodic.qParam w z ^ d * H z)^j =
      overall w d m s L z * (thetaCoord z ^ n * (periods thetaSquare thetaCoord z).1 ^ a *
        (periods thetaSquare thetaCoord z).2 ^ b * H z ^ j) := by
  rw [weightValue,twist_value hn z hz.1,basic_eq a hb z hz,mul_pow (Periodic.qParam w z ^ d),← pow_mul (Periodic.qParam w z),overall]
  have hq : Periodic.qParam w z ^ (d*m) =
      Periodic.qParam w z ^ (d*(m-j)) * Periodic.qParam w z ^ (d*j) := by
    rw [← pow_add,← Nat.mul_add,Nat.sub_add_cancel hj]
  rw [hq]
  ring

theorem aux_expands {σ : K →+* ℂ} {f : PowerSeries K} {H : ℂ → ℂ}
    (hf : FourierAt w d H (fun n => σ (PowerSeries.coeff n f)))
    (hw : w ≠ 0) (a b s n L m j : ℕ) :
    Expands σ (commonParam w)
      (weightSeries K hw a b s n L (d*(m-j)) * (PowerSeries.expand 2 (NeZero.ne 2) f) ^ j)
      (fun z => weightValue w a b s n L (d*(m-j)) z * (Periodic.qParam w z ^ d * H z)^j) :=
  (weight_expands hw σ a b s n L _).mul ((expand_primitive hf).pow j)

end Monodromy
end MockCoefficients
