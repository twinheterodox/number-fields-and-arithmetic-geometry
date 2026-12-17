module

public import MockCoefficients.WronskianRate
public import MockCoefficients.WronskianValence

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Arcs Jet UpperHalfPlane Asymptotics Filter Matrix ModularForm
variable {s : Filter ℍ} {d : ℝ} {n : ℕ} {f : Fin n → ℂ → ℂ} {F : ℍ → ℂ}

theorem decay_determinant (a : Fin n → ℝ)
    (h : ∀ i j : Fin n, Decay s (a i) (restrictH (iteratedDeriv j.val (f i)))) :
    Decay s (∑ i, a i) (restrictH (determinant f)) := by
  change Decay _ _ (fun z : ℍ => (jets f z).det)
  simp only [det_apply,jets,of_apply,Units.smul_def,zsmul_eq_mul]
  apply decay_sum
  intro p
  exact IsBigO.const_mul_left
    (decay_product univ a (fun i => restrictH (iteratedDeriv (p i).val (f i)))
      (fun i => h i (p i))) _

theorem rate_discriminant (k : ℕ) :
    rate (k:ℝ) =O[atImInfty] (discriminant^k) := by
  have he : rate (k:ℝ) = fun z : ℍ => Real.exp (-2*Real.pi*z.im)^k := by
    funext z
    rw [rate,← Real.exp_nat_mul]
    congr 1
    ring
  rw [he]
  exact exp_isBigO_discriminant.pow k

theorem bounded_ratio (hs : s ≤ atImInfty) (hd : Decay s d F)
    {k : ℕ} (hk : (k:ℝ)+1 ≤ 12*d) :
    (F^12 / discriminant^(k+1)) =O[s] (fun _ : ℍ => (1:ℝ)) := by
  have hk' : ((k+1:ℕ):ℝ) ≤ (12:ℕ)*d := by simpa using hk
  have he := IsBigO.trans ((hd.power 12).weaken hk') ((rate_discriminant (k+1)).mono hs)
  obtain ⟨C,hC⟩ := isBigO_iff.mp he
  apply IsBigO.of_bound C
  filter_upwards [hC] with z hz
  rw [Pi.div_apply,norm_div,norm_one,mul_one]
  exact (div_le_iff₀ (norm_pos_iff.mpr (pow_ne_zero _ (discriminant_ne_zero z)))).mpr hz

end Wronskian
end MockCoefficients
