module

public import MockCoefficients.ScaleSupport

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Eigenforms
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
open Finset Filter UpperHalfPlane
open scoped Classical ComplexConjugate ModularForm Modular
variable {r M N : ℕ}

open Arithmetic Jet Arcs Coordinates
variable {d : ℕ} {G : ℂ → ℂ}
variable [NeZero N] [NeZero M] {g : CuspSpace N r}

theorem inflate_shadow (hn : N*d ∣ M) (hd : 0 < d) (hg : restrictH G = (g : ℍ → ℂ)) :
    restrictH (newShadow d r G) = ((d:ℂ)^(r+1) • inflateForm hn r g : CuspSpace M r) := by
  change restrictH (newShadow d r G) = (d:ℂ)^(r+1) • (inflateForm hn r g : ℍ → ℂ)
  rw [inflate_eval hn hd,← hg]
  funext z
  simp only [restrictH,newShadow,oldAt,Pi.smul_apply,smul_eq_mul,smul_V hd]

/-- Any two normalizations preserve precisely the same primitive labels. -/
theorem same_active {g : CuspSpace (N^2) r} {h : CuspSpace (M^2) r}
    (hg : restrictH (newShadow N r G) = (g : ℍ → ℂ))
    (hh : restrictH (newShadow M r G) = (h : ℍ → ℂ)) :
    activeForms g = activeForms h := by
  have hN : N^2*M ∣ (N*M)^2 := by rw [mul_pow,sq M,← mul_assoc]; exact dvd_mul_right ..
  have hM : M^2*N ∣ (N*M)^2 := by rw [mul_comm N M,mul_pow,sq N,← mul_assoc]; exact dvd_mul_right ..
  have h₁ := inflate_shadow hN (NeZero.pos M) hg
  rw [← shadow_product] at h₁
  let v := (M:ℂ)^(r+1) • inflateForm hN r g
  have hv : restrictH (newShadow (M*N) r G) = (v : ℍ → ℂ) := by
    rw [mul_comm M N]
    exact h₁
  rw [shadow_product] at hv
  exact (larger_normalization (NeZero.pos M) hg h₁).symm.trans
    (newShadow_support hM (NeZero.pos N) hh hv)

end Eigenforms
end MockCoefficients
