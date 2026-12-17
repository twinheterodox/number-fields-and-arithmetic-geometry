module

public import MockCoefficients.ThetaWronskian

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

open Minors

theorem theta_integral (K : Type) [Field K] (X : ℕ) :
    Cleared X 1 (thetaSeries K) := by
  intro i _
  rw [Nat.cast_one,one_mul,thetaSeries,PowerSeries.coeff_mk]
  exact isIntegral_natCast _

theorem theta_power (K : Type) [Field K] (X n : ℕ) :
    Cleared X 1 (thetaSeries K ^ n) := by
  simpa only [one_pow] using (theta_integral K X).pow n

theorem w_integral (K : Type) [Field K] [CharZero K] (X : ℕ) :
    Cleared X 1 (W K) := by
  have ha := numerator_integral K X
  have hp := theta_power K X 4
  have hf := (euler_cleared ha).mul hp
  have hg := ha.mul (euler_cleared hp)
  intro i hi
  rw [W,map_sub,mul_sub]
  exact (hf i hi).sub (hg i hi)

theorem j_integral (K : Type) [Field K] (X : ℕ) :
    Cleared X 1 (J K) := by
  have he := (euler_cleared (theta_power K X 2)).mul ((theta_power K X 4).pow 2)
  simpa only [J,one_pow,one_mul] using he

def basicFactor (K : Type) [Field K] (a b s : ℕ) :=
  (thetaSeries K ^ 2)^a * J K ^ b * W K ^ (s-b)

theorem basic_integral (K : Type) [Field K] [CharZero K] (X a b s : ℕ) :
    Cleared X 1 (basicFactor K a b s) := by
  have he := (((theta_power K X 2).pow a).mul ((j_integral K X).pow b)).mul
    ((w_integral K X).pow (s-b))
  simpa only [basicFactor,one_pow,one_mul] using he

end Monodromy
end MockCoefficients
