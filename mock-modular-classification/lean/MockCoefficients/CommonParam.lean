module

public import MockCoefficients.ThetaWeight
public import MockCoefficients.MinorReindex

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

open UpperHalfPlane Minors
variable {w d : ℕ} {K : Type} [Field K]

def commonParam (w : ℕ) (z : ℍ) := Periodic.qParam (2*w) z

theorem common_width (w : ℕ) (z : ℍ) :
    commonParam w z ^ 2 = Periodic.qParam w z := by
  rw [commonParam,Periodic.qParam,Periodic.qParam,← Complex.exp_nat_mul,
    Complex.ofReal_mul,Complex.ofReal_ofNat,Nat.cast_ofNat]
  congr 1
  ring

theorem common_theta (hw : w ≠ 0) (z : ℍ) :
    commonParam w z ^ w = param z := by
  rw [commonParam,param,Periodic.qParam,Periodic.qParam,← Complex.exp_nat_mul,
    Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_natCast]
  congr 1
  field_simp [Nat.cast_ne_zero.mpr hw]

theorem expand_twist (hw : w ≠ 0) (σ : K →+* ℂ) (n H : ℕ) :
    Expands σ (commonParam w) (PowerSeries.expand w hw (twistFactor K n H))
      (fun z => thetaRatio z ^ n * (jacobiTheta z ^ 4) ^ (H-n)) := by
  apply Expands.reindex
  simp only [common_theta hw]
  exact twist_expands σ

theorem expand_primitive {σ : K →+* ℂ} {f : PowerSeries K} {H : ℂ → ℂ}
    (h : FourierAt w d H (fun n => σ (PowerSeries.coeff n f))) :
    Expands σ (commonParam w) (PowerSeries.expand 2 (NeZero.ne 2) f)
      (fun z => Periodic.qParam w z ^ d * H z) := by
  apply Expands.reindex
  intro z
  simp only [common_width]
  exact h.sum _ z.im_pos

end Monodromy
end MockCoefficients
