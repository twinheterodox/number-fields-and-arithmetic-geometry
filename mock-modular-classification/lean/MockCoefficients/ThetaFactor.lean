module

public import MockCoefficients.ThetaIntegral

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
variable {w : ℕ} {K : Type} [Field K]

def basicValue (a b s : ℕ) (z : ℍ) :=
  thetaSquare z ^ a * jValue z ^ b * wValue z ^ (s-b)

theorem basic_expands (σ : K →+* ℂ) (a b s : ℕ) :
    Expands σ param (basicFactor K a b s) (basicValue a b s) :=
  (((square_expands σ).pow a).mul ((j_expands σ).pow b)).mul ((w_expands σ).pow _)

theorem basic_eq (a : ℕ) {b s : ℕ} (h : b ≤ s) (z : ℍ) (hz : z ∈ regularPoints) :
    basicValue a b s z = wValue z ^ s * (periods thetaSquare thetaCoord z).1 ^ a *
      (periods thetaSquare thetaCoord z).2 ^ b := by
  rw [basicValue,j_identity z hz,mul_pow]
  have he : wValue z ^ b * wValue z ^ (s-b) = wValue z ^ s := by rw [← pow_add,Nat.add_sub_of_le h]
  dsimp only [periods]
  rw [← he]
  ring

def weightSeries (K : Type) [Field K] (hw : w ≠ 0) (a b s n L l : ℕ) :=
  PowerSeries.expand w hw (twistFactor K n L * basicFactor K a b s) *
    (PowerSeries.X : PowerSeries K) ^ (2*l)

def weightValue (w a b s n L l : ℕ) (z : ℍ) :=
  thetaRatio z ^ n * (jacobiTheta z ^ 4) ^ (L-n) * basicValue a b s z *
    Periodic.qParam w z ^ l

theorem x_expands (σ : K →+* ℂ) (t : ℍ → ℂ) : Expands σ t PowerSeries.X t := by
  intro z
  refine (hasSum_ite_eq (1:ℕ) (t z)).congr_fun ?_
  intro i
  by_cases hi : i = 1 <;> simp [PowerSeries.coeff_X,hi]

theorem weight_expands (hw : w ≠ 0) (σ : K →+* ℂ) (a b s n L l : ℕ) :
    Expands σ (commonParam w) (weightSeries K hw a b s n L l) (weightValue w a b s n L l) := by
  have he : Expands σ (commonParam w) (PowerSeries.expand w hw (basicFactor K a b s))
      (basicValue a b s) := by
    apply Expands.reindex
    simp only [common_theta hw]
    exact basic_expands σ a b s
  have hh := ((expand_twist hw σ n L).mul he).mul ((x_expands σ (commonParam w)).pow (2*l))
  rw [weightSeries,map_mul]
  simp only [pow_mul (commonParam w _),common_width] at hh
  exact hh

theorem weight_integral [CharZero K] (hw : w ≠ 0) (a b s n L l X : ℕ) :
    Cleared X 1 (weightSeries K hw a b s n L l) := by
  have hx : Cleared X 1 (PowerSeries.X : PowerSeries K) := by
    intro i _
    rw [PowerSeries.coeff_X,Nat.cast_one,one_mul]
    split
    · exact isIntegral_one
    · exact isIntegral_zero
  have h := (((twist_integral K X n L).mul (basic_integral K X a b s)).reindex hw).mul
    (hx.pow (2*l))
  simpa only [weightSeries,one_pow,one_mul] using h

end Monodromy
end MockCoefficients
