module

public import MockCoefficients.OrthogonalCopies

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Eigenforms
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
open Finset Filter UpperHalfPlane
open scoped Classical ComplexConjugate ModularForm Modular
variable {r M N : ℕ}

open CongruenceSubgroup
variable [NeZero N] {ε : DirichletCharacter ℂ N} {p q : ℕ}

theorem on_forms (r N : ℕ) [NeZero N] (p : ℕ) :
    ∃ L : Module.End ℂ (Forms r N), ∀ (f : Forms r N) (χ : DirichletCharacter ℂ N)
      (hf : Weight.HasCharacter r f χ), L f = hf.transform p := by
  let v : Forms r N →ₗ[ℂ] (ℍ → ℂ) := coeLinear _ _
  obtain ⟨w,hw⟩ := v.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (show Function.Injective v from DFunLike.coe_injective))
  obtain ⟨A,hA⟩ := commonOp r N p
  refine ⟨w.comp (A.comp v),fun f χ hf => ?_⟩
  change w (A (f : ℍ → ℂ)) = _
  rw [hA _ χ hf]
  exact DFunLike.congr_fun hw (hf.transform p)

omit [NeZero N] in
theorem prime_commute (a b : ℕ → ℂ) (hb : b 1 = 1) (hp : p.Prime) (hq : q.Prime) (n : ℕ) :
    heckeCoeff b (heckeCoeff b a q) p n = heckeCoeff b (heckeCoeff b a p) q n := by
  by_cases he : p = q
  · rw [he]
  have hc := (Nat.coprime_primes hp hq).mpr he
  have aux {x y : ℕ} (h : x.Coprime y) (hd : y ∣ n) : x ∣ n/y ↔ x ∣ n := by
    have ht := h.dvd_mul_left (n := n/y)
    rw [Nat.mul_div_cancel' hd] at ht; exact ht.symm
  simp only [heckeCoeff_prime _ _ hb hp,heckeCoeff_prime _ _ hb hq,
    hc.dvd_mul_left,hc.symm.dvd_mul_left]
  rw [mul_left_comm q p n]
  by_cases h : p ∣ n
  · simp only [ite_eq_left h,Nat.mul_div_assoc _ h,aux hc.symm h]
    by_cases h' : q ∣ n
    · simp only [ite_eq_left h',Nat.mul_div_assoc _ h',aux hc h',ite_eq_left h]
      rw [Nat.div_right_comm n p q]
      ring
    simp only [ite_eq_right h']
    ring
  simp only [ite_eq_right h]
  by_cases h' : q ∣ n
  · simp only [ite_eq_left h',Nat.mul_div_assoc _ h',aux hc h',ite_eq_right h]
    ring
  simp only [ite_eq_right h']
  ring

theorem transform_comm {f : Forms r N} (hf : Weight.HasCharacter r f ε)
    (hp : p.Prime) (hq : q.Prime) :
    (hf.transform_char q).transform p = (hf.transform_char p).transform q := by
  apply Weight.coeff_ext
  intro n _
  rw [Weight.HasCharacter.coeff_transform _ hp.pos,
    Weight.HasCharacter.coeff_transform _ hq.pos]
  have ep := funext (hf.coeff_transform hp.pos)
  have eq := funext (hf.coeff_transform hq.pos)
  rw [ep,eq]
  exact prime_commute _ _ (neb_one ..) hp hq n

end Eigenforms
end MockCoefficients
