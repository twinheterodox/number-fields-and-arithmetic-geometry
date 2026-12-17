module

public import MockCoefficients.ScaleIndex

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

theorem inflated_support (hn : N*d ∣ M) (hd : 0 < d)
    {c : ℂ} (hc : c ≠ 0) (g : CuspSpace N r) :
    activeForms (c • inflateForm hn r g) = activeForms g := by
  ext t
  simp only [activeForms,Finset.mem_image,Finsupp.mem_support_iff,map_smul,
    Finsupp.smul_apply,smul_eq_mul,ne_eq,mul_eq_zero,hc,false_or]
  constructor
  · rintro ⟨j,hj,ht⟩
    obtain ⟨i,rfl⟩ : ∃ i : Copy r N, i.inflate hn = j := by
      by_contra! hm
      exact hj (inflate_other hn g j hm)
    rw [inflate_coeff hn hd] at hj
    exact ⟨i,hj,ht⟩
  · rintro ⟨i,hi,ht⟩
    exact ⟨i.inflate hn,by rwa [inflate_coeff hn hd],ht⟩

theorem newShadow_support (hn : N*d ∣ M) (hd : 0 < d)
    (hg : restrictH G = (g : ℍ → ℂ))
    {g' : CuspSpace M r} (hg' : restrictH (newShadow d r G) = (g' : ℍ → ℂ)) :
    activeForms g' = activeForms g := by
  have he : g' = (d:ℂ)^(r+1) • inflateForm hn r g := by
    apply DFunLike.coe_injective
    change (g' : ℍ → ℂ) = (d:ℂ)^(r+1) • (inflateForm hn r g : ℍ → ℂ)
    rw [← hg',inflate_eval hn hd,← hg]
    funext z
    simp only [restrictH,newShadow,oldAt,Pi.smul_apply,smul_eq_mul,smul_V hd]
  rw [he]
  exact inflated_support hn hd (pow_ne_zero _ (by exact_mod_cast hd.ne')) g

omit [NeZero N] [NeZero M] in
theorem shadow_product (m d r : ℕ) (G : ℂ → ℂ) :
    newShadow (m*d) r G = newShadow d r (newShadow m r G) := by
  funext z
  simp only [newShadow,Nat.cast_mul,mul_pow,mul_assoc]
  ring

omit [NeZero N] [NeZero M] in
theorem larger_normalization {m : ℕ} [NeZero (m^2)] [NeZero ((m*d)^2)]
    (hd : 0 < d) {g : CuspSpace (m^2) r} {h : CuspSpace ((m*d)^2) r}
    (hg : restrictH (newShadow m r G) = (g : ℍ → ℂ))
    (hh : restrictH (newShadow (m*d) r G) = (h : ℍ → ℂ)) :
    activeForms h = activeForms g := by
  rw [shadow_product] at hh
  exact newShadow_support (by rw [mul_pow,sq d,← mul_assoc]; exact dvd_mul_right ..) hd hg hh

end Eigenforms
end MockCoefficients
