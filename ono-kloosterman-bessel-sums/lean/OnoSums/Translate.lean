module

public import OnoSums.CM

@[expose] public section
noncomputable section
namespace OnoSums
open ZMod AddChar

variable {s : ℕ} [NeZero s]

def twistWeights (χ : ZMod s → ℂ) : ZMod s → ℂ :=
  dft.symm fun a => χ (-a)

theorem translate_fourier (χ : ZMod s → ℂ) (n : ZMod s) :
    ∑ j, twistWeights χ j * stdAddChar (j*n) = χ n := by
  have h := congrFun (dft.apply_symm_apply (fun a => χ (-a))) (-n)
  simpa only [twistWeights,dft_apply,mul_neg,neg_neg,smul_eq_mul,mul_comm] using h

theorem translate_parity {χ : ZMod s → ℂ} {e : ℂ}
    (he : ∀ a, χ (-a) = e * χ a) (j : ZMod s) :
    twistWeights χ (-j) = e * twistWeights χ j := by
  have h : (fun a => twistWeights χ (-a)) = e • twistWeights χ := by
    apply dft.injective
    rw [dft_comp_neg,_root_.map_smul,twistWeights,LinearEquiv.apply_symm_apply]
    exact funext fun a => he (-a)
  exact congrFun h j

theorem translate_algebraic {χ : ZMod s → ℂ} (hc : ∀ a, χ a ∈ A) (j : ZMod s) :
    twistWeights χ j ∈ A := by
  rw [twistWeights,invDFT_apply,smul_eq_mul]
  refine A.mul_mem (A.inv_mem (A.natCast_mem _)) (A.sum_mem fun i _ => ?_)
  rw [smul_eq_mul]
  refine A.mul_mem ?_ (hc _)
  have h : stdAddChar (i*j) ^ s = 1 := by
    rw [← map_nsmul_eq_pow,nsmul_eq_mul,natCast_self,zero_mul,map_zero_eq_one]
  exact mem_algebraicClosure_iff.mpr (IsIntegral.of_pow (NeZero.pos s)
    (h.symm ▸ (isIntegral_one : IsIntegral ℚ (1:ℂ)))).isAlgebraic

end OnoSums
