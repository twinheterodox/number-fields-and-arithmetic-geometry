module

public import Adelic.Norm

@[expose] public section
noncomputable section
namespace Adelic
open Finset
open scoped NumberField

def clearBound (d n B C : ℕ) := d + d*n*B + C

def transferBound (d n B C M : ℕ) := (clearBound d n B C + 1)*M + 2

structure Spectrum (I : Type) (q d M : ℕ) where
  E : Type
  [field : Field E]
  [number : NumberField E]
  [normal : IsGalois ℚ E]
  small : Module.finrank ℚ E ≤ M
  ι : E →+* ℂ
  a : I → 𝓞 E
  pure : ∀ i, ∀ σ : E ≃ₐ[ℚ] E, ‖ι (σ (a i))‖ = (q : ℝ)^d

attribute [instance] Spectrum.field Spectrum.number Spectrum.normal

namespace Spectrum
variable {I k k' : Type} {q d M n B C ℓ : ℕ} (u : Spectrum I q d M)
  [Field k] [Field k'] (r : 𝓞 u.E →+* k) (r' : 𝓞 u.E →+* k')

def value (i : I) := r (u.a i) / (q:k)^d

theorem pure_prod (s : Finset I) (σ : u.E ≃ₐ[ℚ] u.E) :
    ‖u.ι (σ ((∏ i ∈ s, u.a i : 𝓞 u.E) : u.E))‖ = (q:ℝ)^(d*s.card) := by
  rw [NumberField.RingOfIntegers.coe_eq_algebraMap,map_prod,map_prod,map_prod,norm_prod]
  simp only [← NumberField.RingOfIntegers.coe_eq_algebraMap,u.pure,prod_const,pow_mul]

theorem clear (s : Finset I) (c : ℤ) (hqk : (q:k) ≠ 0) :
    (∏ i ∈ s, u.value r i)^B = (q:k)^c ↔
    r ((∏ i ∈ s, u.a i)^B * (q:𝓞 u.E)^(-c).toNat) =
      r ((q:𝓞 u.E)^(d*s.card*B + c.toNat)) := by
  have hc : (q:k)^c = (q:k)^c.toNat / (q:k)^(-c).toNat := by
    rw [← zpow_natCast,← zpow_natCast,← zpow_sub₀ hqk,Int.toNat_sub_toNat_neg]
  simp only [value,prod_div_distrib,prod_const,div_pow,hc,map_mul,map_pow,map_prod,
    map_natCast,pow_add,pow_mul]
  rw [div_eq_div_iff (by positivity) (by positivity),mul_comm ((q:k)^c.toNat)]

variable [CharP k ℓ]

theorem cutoff (hq : 2 ≤ q) (hl : q^transferBound d n B C M < ℓ) :
    q^((clearBound d n B C + 1) * Module.finrank ℚ u.E) < ℓ :=
  lt_of_le_of_lt (Nat.pow_le_pow_right (by omega)
    ((Nat.mul_le_mul_left _ u.small).trans (Nat.le_add_right _ 2))) hl

theorem equal (hq : 2 ≤ q) (hl : q^transferBound d n B C M < ℓ)
    (hqk : (q:k) ≠ 0) {i j : I} (h : u.value r i = u.value r j) :
    u.value r' i = u.value r' j := by
  have hx : ∀ i, ∀ σ : u.E ≃ₐ[ℚ] u.E, ‖u.ι (σ (u.a i))‖ ≤ (q:ℝ)^clearBound d n B C := by
    intro a σ
    rw [u.pure]
    exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ q by omega))
      (by unfold clearBound; omega)
  unfold value at *
  have he := (div_left_inj₀ (pow_ne_zero d hqk)).mp h
  rw [same_of_reduce u.ι r hq (u.cutoff hq hl) (hx i) (hx j) he]

theorem exterior [Fintype I] (hI : Fintype.card I ≤ n) (hq : 2 ≤ q)
    (hl : q^transferBound d n B C M < ℓ) (hqk : (q:k) ≠ 0) (hqk' : (q:k') ≠ 0)
    (s : Finset I) {c : ℤ} (hc : c.natAbs ≤ C)
    (h : (∏ i ∈ s, u.value r i)^B = (q:k)^c) :
    c = 0 ∧ (∏ i ∈ s, u.value r' i)^B = 1 := by
  let x := (∏ i ∈ s, u.a i)^B * (q:𝓞 u.E)^(-c).toNat
  let y := (q:𝓞 u.E)^(d*s.card*B + c.toNat)
  have h₁ : ∀ σ : u.E ≃ₐ[ℚ] u.E, ‖u.ι (σ x)‖ = (q:ℝ)^(d*s.card*B + (-c).toNat) := by
    intro σ
    dsimp only [x]
    simp only [map_mul,map_pow,map_natCast,
      norm_mul,norm_pow,Complex.norm_natCast,pow_add]
    rw [← NumberField.RingOfIntegers.coe_eq_algebraMap,u.pure_prod,pow_mul _ _ B]
  have h₂ : ∀ σ : u.E ≃ₐ[ℚ] u.E, ‖u.ι (σ y)‖ = (q:ℝ)^(d*s.card*B + c.toNat) := by
    intro σ
    simp only [y,map_pow,map_natCast,
      norm_pow,Complex.norm_natCast]
  have hn := Nat.mul_le_mul_right B (Nat.mul_le_mul_left d (s.card_le_univ.trans hI))
  have hp : 1 < (q:ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hxy : x = y := by
    apply same_of_reduce u.ι r hq (u.cutoff hq hl) _ _ ((u.clear r s c hqk).mp h)
    · intro σ
      rw [h₁]
      exact pow_le_pow_right₀ hp.le (by unfold clearBound; omega)
    · intro σ
      rw [h₂]
      exact pow_le_pow_right₀ hp.le (by unfold clearBound; omega)
  have hh := h₁ (AlgEquiv.refl : u.E ≃ₐ[ℚ] u.E)
  rw [hxy,h₂] at hh
  have he := (pow_right_strictMono₀ hp).injective hh
  have hz : c = 0 := by omega
  have ht := (u.clear r' (B := B) s c hqk').mpr (congrArg r' hxy)
  exact ⟨hz,by simpa only [hz,zpow_zero] using ht⟩

end Spectrum
end Adelic
