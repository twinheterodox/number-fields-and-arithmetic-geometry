module

public import MockCoefficients.Translate

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


namespace Projection
open Complex
open scoped Classical ComplexConjugate

variable {q r : ℕ} {w : ℝ} {F : ℂ → ℂ} {z : ℂ}

/-- Twice the Wirtinger derivative in the conjugate coordinate. -/
def anti (F : ℂ → ℂ) (z : ℂ) := fderiv ℝ F z 1 + I * fderiv ℝ F z I

/-- The shadow operator in weight -s. -/
def xi (s : ℕ) (F : ℂ → ℂ) (z : ℂ) := I * ((z.im:ℂ) ^ s)⁻¹ * conj (anti F z)

theorem shifted {a : ℂ} (h : DifferentiableAt ℝ F (z + a)) :
    HasFDerivAt (fun v => F (v + a)) (fderiv ℝ F (z + a)) z := by
  exact h.hasFDerivAt.comp (f := fun v => v + a) z ((hasFDerivAt_id z).add_const a)

theorem project_deriv (h : ∀ j ∈ range q, DifferentiableAt ℝ F (z + ↑(shift w q j)))
    (v : ℂ) :
    fderiv ℝ (project w q r F) z v =
      average q r (fun j => fderiv ℝ F (z + ↑(shift w q j)) v) := by
  have e := (HasFDerivAt.fun_sum (u := range q) (fun j hj =>
    (shifted (h j hj)).const_mul (phase q r j)⁻¹)).const_mul (q:ℂ)⁻¹
  unfold project
  erw [e.fderiv]
  simp only [_root_.smul_apply,_root_.sum_apply,smul_eq_mul,average]

theorem project_anti (h : ∀ j ∈ range q, DifferentiableAt ℝ F (z + ↑(shift w q j))) :
    anti (project w q r F) z = average q r (fun j => anti F (z + ↑(shift w q j))) := by
  simp only [anti,project_deriv h,average,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

def reverseAverage (q r : ℕ) (x : ℕ → ℂ) :=
  (q:ℂ)⁻¹ * ∑ j ∈ range q, phase q r j * x j

theorem xi_project (s : ℕ) (h : ∀ j ∈ range q, DifferentiableAt ℝ F (z + ↑(shift w q j))) :
    xi s (project w q r F) z =
      reverseAverage q r (fun j => xi s F (z + ↑(shift w q j))) := by
  rw [xi,project_anti h]
  simp only [average,reverseAverage,map_mul,map_inv₀,map_natCast,map_sum,phase_conj,inv_inv,
    xi,add_im,ofReal_im,add_zero,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Projection


namespace Projection
open Complex
open scoped Classical ComplexConjugate

variable {q r : ℕ} {w : ℝ} {F : ℂ → ℂ} {z : ℂ}

theorem reverse_move (hw : 0 < w) (hq : 0 < q) (r n : ℕ) (z a : ℂ) :
    reverseAverage q r (fun j => a * Periodic.qParam w (z + ↑(shift w q j)) ^ n) =
      if n+r ≡ 0 [MOD q] then a * Periodic.qParam w z ^ n else 0 := by
  have he (j : ℕ) : phase q r j * (a * Periodic.qParam w (z + ↑(shift w q j)) ^ n) =
      (phase q 0 j)⁻¹ * (phase q (n+r) j * (a * Periodic.qParam w z ^ n)) := by
    rw [moved hw,mul_pow]
    simp only [phase,zero_mul,pow_zero,inv_one,one_mul,add_mul,pow_add,
      mul_comm n j,pow_mul]
    ring
  rw [reverseAverage,← coefficient hq (n+r) 0,average]
  simp_rw [he]

/-- Conjugate linearity in the shadow operator reverses the selected residue. -/
theorem shadow_series (hw : 0 < w) (hq : 0 < q) (r s : ℕ)
    (hf : ∀ u : ℂ, 0 < u.im → DifferentiableAt ℝ F u)
    {a : ℕ → ℂ} (ha : ∀ u : ℂ, 0 < u.im →
      HasSum (fun n => a n * Periodic.qParam w u ^ n) (xi s F u)) (hz : 0 < z.im) :
    HasSum (fun n => if n+r ≡ 0 [MOD q] then a n * Periodic.qParam w z ^ n else 0)
      (xi s (project w q r F) z) := by
  rw [xi_project s (fun j _ => hf _ (by simpa using hz))]
  have hx (j : ℕ) (_ : j ∈ range q) :=
    (ha (z + ↑(shift w q j)) (by simpa using hz)).mul_left (phase q r j)
  have ht := (hasSum_sum hx).mul_left (q:ℂ)⁻¹
  change HasSum (fun n => reverseAverage q r
    (fun j => a n * Periodic.qParam w (z + ↑(shift w q j)) ^ n)) _ at ht
  simp_rw [reverse_move hw hq] at ht
  exact ht

end Projection

end MockCoefficients
