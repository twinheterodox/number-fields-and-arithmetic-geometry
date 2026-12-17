module

public import MockCoefficients.ThetaNumerator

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

def evenSeries (K : Type) [Field K] : PowerSeries K :=
  PowerSeries.mk fun n => if Even n then (thetaCoeff n : K) else 0

def oddSeries (K : Type) [Field K] : PowerSeries K :=
  PowerSeries.mk fun n => if Odd n ∧ ∃ j : ℕ, j^2 = n then (1:K) else 0

theorem theta_split (K : Type) [Field K] :
    thetaSeries K = evenSeries K + 2 * oddSeries K := by
  apply PowerSeries.ext
  intro n
  simp only [thetaSeries,evenSeries,oddSeries,PowerSeries.coeff_mk,map_add,
    PowerSeries.coeff_ofNat_mul]
  rcases Nat.even_or_odd n with hn|hn
  · simp [hn,Nat.not_odd_iff_even.mpr hn]
  · have hz : n ≠ 0 := fun h => by subst n; simp at hn
    simp only [hn,Nat.not_even_iff_odd.mpr hn,thetaCoeff,hz,true_and,ite_false]
    split_ifs <;> norm_num

theorem signed_split (K : Type) [Field K] :
    signedSeries K = evenSeries K - 2 * oddSeries K := by
  apply PowerSeries.ext
  intro n
  simp only [signedSeries,evenSeries,oddSeries,PowerSeries.coeff_mk,map_sub,
    PowerSeries.coeff_ofNat_mul]
  rcases Nat.even_or_odd n with hn|hn
  · simp [hn,Nat.not_odd_iff_even.mpr hn,hn.neg_one_pow]
  · have hz : n ≠ 0 := fun h => by subst n; simp at hn
    simp only [hn,Nat.not_even_iff_odd.mpr hn,hn.neg_one_pow,thetaCoeff,hz,true_and,ite_false]
    split_ifs <;> norm_num

theorem numerator_split (K : Type) [Field K] [CharZero K] :
    numerator K = evenSeries K * oddSeries K * (evenSeries K ^ 2 + 4 * oddSeries K ^ 2) := by
  rw [numerator,theta_split,signed_split]
  let E := evenSeries K
  let O := oddSeries K
  have he : (E + 2 * O)^4 - (E - 2 * O)^4 = (16:K) • (E * O * (E^2 + 4 * O^2)) := by
    rw [Algebra.smul_def,map_ofNat]
    ring
  rw [he,inv_smul_smul₀ (by norm_num : (16:K) ≠ 0)]

theorem numerator_integral (K : Type) [Field K] [CharZero K] (X : ℕ) :
    Cleared X 1 (numerator K) := by
  have he : Cleared X 1 (evenSeries K) := by
    intro n _
    simp only [evenSeries,Nat.cast_one,one_mul,PowerSeries.coeff_mk]
    split
    · exact isIntegral_natCast _
    · exact isIntegral_zero
  have ho : Cleared X 1 (oddSeries K) := by
    intro n _
    simp only [oddSeries,Nat.cast_one,one_mul,PowerSeries.coeff_mk]
    split
    · exact isIntegral_one
    · exact isIntegral_zero
  rw [numerator_split]
  apply (he.mul ho).mul (E := 1)
  intro n hn
  have ha := he.pow 2 n hn
  have hb := ho.pow 2 n hn
  simp only [map_add,PowerSeries.coeff_ofNat_mul,one_pow,Nat.cast_one,one_mul] at ha hb ⊢
  exact ha.add ((show IsIntegral ℤ (4:K) by exact_mod_cast (isIntegral_natCast (R := ℤ)
    (B := K) 4)).mul hb)

end Monodromy
end MockCoefficients
