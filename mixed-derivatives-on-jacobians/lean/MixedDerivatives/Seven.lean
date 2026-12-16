module

public import MixedDerivatives.Translated

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset

open Jet
variable {R K : Type} [CommRing R] [Field K] {p N l g : ℕ}
    {r : Reduction R K p} {x z : Fin g → R} {s : ℕ → ℕ} {F : Fields R}

variable [CharP K p]
open scoped IsMulCommutative

variable {O L : Type} [CommRing O] [Field L] [CharP L p]
    [IsDomain R] [CharZero R] [Field.FG K]

def seven (a b i : ℕ) := if i=0 then a else if i=1 then b else 4

theorem seven_shape {a b : ℕ} (hp : p.Prime) (h : 7 < p)
    (he : (p ≡ 2 [MOD 7] ∧ a=1 ∧ b=2) ∨ (p ≡ 4 [MOD 7] ∧ a=2 ∧ b=1)) :
    Shape p 7 1 (seven a b) := by
  have ho := hp.odd_of_ne_two (by omega)
  rcases he with ⟨he,rfl,rfl⟩|⟨he,rfl,rfl⟩
  · refine ⟨hp,ho,h,?_,?_,by decide,by decide,?_,?_⟩
    · intro i _; unfold seven; split_ifs <;> decide
    · intro i hi; rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> decide
    · intro i hi
      apply Nat.ModEq.trans _ (he.symm.mul_right _)
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> decide
    · exact (show seven 1 2 0 ≡ 2 * seven 1 2 2 [MOD 7] by decide).trans (he.symm.mul_right _)
  · refine ⟨hp,ho,h,?_,?_,by decide,by decide,?_,?_⟩
    · intro i _; unfold seven; split_ifs <;> decide
    · intro i hi; rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> decide
    · intro i hi
      apply Nat.ModEq.trans _ (he.symm.mul_right _)
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> decide
    · exact (show seven 2 1 0 ≡ 4 * seven 2 1 2 [MOD 7] by decide).trans (he.symm.mul_right _)

omit [CharP K p] [IsDomain R] [CharZero R] [Field.FG K] in
theorem Divisor.seven_model {a b : ℕ} (c : Divisor 7 r x z) (hp : p.Prime) (h : 7 < p)
    (he : (p ≡ 2 [MOD 7] ∧ a=1 ∧ b=2) ∨ (p ≡ 4 [MOD 7] ∧ a=2 ∧ b=1))
    (hP : dualAt 7 a x z (F.field 0)) (hQ : dualAt 7 b x z (F.field 1)) :
    Model 7 1 r x z (seven a b) F := by
  apply c.model (seven_shape hp h he)
  intro i hi
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · exact hP
  · exact hQ

theorem eleven_constants :
    rowScale 11 7 (seven 2 1) 1 = 50 ∧ rowStep 11 7 (seven 2 1) = 70 := by decide

variable {r₁ : Reduction R K 11} [CharP K 11] [CharP L 11]

theorem Divisor.eleven_law [IsDomain O] [CharZero O]
    (c : Divisor 7 r₁ x z) (hP : dualAt 7 2 x z (F.field 0)) (hQ : dualAt 7 1 x z (F.field 1))
    (t : Mark 11 F O) (q : Reduction O L 11) (hr : ∀ j, x j ∈ t.regular) (k u : ℕ) :
    let a := t.atPoint (mixedAt F (11+k*1330) (9+u*1330) (∏ j, x j))
    Exact 11 (k*11+u*121) a ∧
      ∃ y : O, a = (11:O)^(k*11+u*121)*y ∧ q.map y = 5*4^(k+u) := by
  have m := c.seven_model (F:=F) (by decide) (by decide)
    (Or.inr ⟨by decide,rfl,rfl⟩) hP hQ
  have hg : g = 3 := by have := c.size;omega
  have he : component F x z (seven 2 1 2) 1 = ∏ j, x j := by
    have hh := integral_product x z (F.field 1) c.size (by omega) hQ
    rw [show g+1=4 by omega, show (-1:R)^4=1 by ring,one_mul] at hh
    exact hh
  have hreg : component F x z (seven 2 1 2) 1 ∈ t.regular := by
    rw [he];exact t.regular.prod_mem fun j _ => hr j
  obtain ⟨y,hy,hv⟩ := m.first_lattice t q hreg 1 k u (by decide) (by decide)
  rw [he] at hy
  norm_num at hy
  have h₁ : -(50:L) = 5 := by
    simpa only [map_neg,map_ofNat] using congrArg (ZMod.castHom (dvd_refl 11) L) (show -(50:ZMod 11)=5 by decide)
  have h₂ : (70:L) = 4 := by
    simpa only [map_ofNat] using congrArg (ZMod.castHom (dvd_refl 11) L) (show (70:ZMod 11)=4 by decide)
  rw [eleven_constants.1,eleven_constants.2] at hv
  norm_num only [Nat.cast_ofNat] at hv
  rw [h₁,h₂] at hv
  refine ⟨?_,y,hy,hv⟩
  have hne := (m.toShape.row_units 1 L)
  have hd : q.map y ≠ 0 := by
    rw [hv,← h₁,← h₂]
    rw [eleven_constants.1,eleven_constants.2] at hne
    norm_num only [Nat.cast_ofNat] at hne
    exact mul_ne_zero (neg_ne_zero.mpr hne.1) (pow_ne_zero _ hne.2)
  have hvv := (value 11 (k*11+u*121) q.map (by norm_num) q.kernel y).mpr hd
  norm_num at hvv
  rwa [hy]
end MixedDerivatives
