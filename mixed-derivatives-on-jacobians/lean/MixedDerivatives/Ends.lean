module

public import MixedDerivatives.Walk
public import MixedDerivatives.Iterate

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset


theorem restricted {A : Type} [CommRing A] (p l : ℕ) (D : ℕ → A) (H : ℕ → ℕ)
    (hp : p.Prime) (hs : Short p l D H) (hd : (p:A) ∣ D l^p) (i : ℕ) (hi : i ≤ l) :
    (p:A) ∣ D i ^ (p^(l+1-i)) := by
  obtain ⟨u,_,hu⟩ := walk p l D H hp hs l 1 0 le_rfl i hi (by intros; omega)
  rw [zero_add, pow_one, pow_one, show 1+(l-i)=l+1-i by omega] at hu
  have := dvd_add hu (dvd_mul_of_dvd_right hd (u:A))
  rwa [sub_add_cancel] at this

theorem forward {A : Type} [CommRing A] (p l : ℕ) (D : ℕ → A) (H : ℕ → ℕ)
    (hp : p.Prime) (hs : Short p l D H) (hd : (p:A) ∣ D l^p) (i : ℕ) (hi : i ≤ l) :
    ∃ u : ℕ, (u:ZMod p) = ∏ j ∈ Ico i l, (H j : ZMod p) ∧
    (p:A)^(p^(i+1)+1) ∣ D i ^ (p^(l+2)) - (u:A)*D l^(p^(i+2)) := by
  have h : ∀ t, i ≤ t → t < l → 0 < p^(i+1) →
      ∃ R : ℕ, 2 ≤ R ∧ p^(i+2+(l-(t+1))) = p^(i+1)*R ∧ (p:A) ∣ D (t+1)^R := by
    intro t _ ht _
    refine ⟨p^(l+1-(t+1)), ?_, ?_, restricted p l D H hp hs hd (t+1) ht⟩
    · exact hp.two_le.trans (le_self_pow₀ hp.one_lt.le (by omega))
    · rw [← pow_add, show i+2+(l-(t+1)) = i+1+(l+1-(t+1)) by omega]
  have e := walk p l D H hp hs l (i+2) (p^(i+1)) le_rfl i hi h
  rwa [show i+2+(l-i) = l+2 by omega] at e

theorem around {A : Type} [CommRing A] (p l : ℕ) (D : ℕ → A) (H : ℕ → ℕ)
    (hp : p.Prime) (hs : Short p l D H) (v : ℕ) (hv : Long p l D v)
    (i : ℕ) (hi : i ≤ l) :
    ∃ u : ℕ, (u:ZMod p) = (v:ZMod p) * ∏ j ∈ range i, (H j : ZMod p) ∧
    ∃ W : A, D l ^ (p^(i+2)) = (p:A)^(p^(i+1)) * ((u:A)*D i + p * W) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨c,hc,hc'⟩ := walk p l D H hp hs i 0 0 hi 0 (Nat.zero_le _) (by intros; omega)
  rw [zero_add, pow_one, zero_add, Nat.sub_zero, pow_zero, pow_one] at hc'
  rw [Nat.Ico_zero_eq_range] at hc
  obtain ⟨V,hV⟩ := hv
  let x := (v:A)*D 0 + (p:A)*V
  have e : (p:A) ∣ x - (v:A)*D 0 := by
    unfold x; rw [add_sub_cancel_left]; exact dvd_mul_right _ _
  have e₁ := power_difference p (p^i) _ _ e
  rw [mul_pow] at e₁
  have e₂ := dvd_add e₁ (dvd_mul_of_dvd_right hc' ((v:A)^(p^i)))
  rw [mul_sub, sub_add_sub_cancel, ← mul_assoc] at e₂
  obtain ⟨W,hW⟩ := e₂
  refine ⟨v^(p^i)*c, ?_, W, ?_⟩
  · rw [Nat.cast_mul, Nat.cast_pow, ZMod.pow_card_pow, hc]
  · rw [Nat.cast_mul, Nat.cast_pow, show i+2=2+i by omega, pow_add p 2, pow_mul, hV, mul_pow,
      ← pow_mul, pow_succ' p i]
    rw [sub_eq_iff_eq_add.mp hW, add_comm ((p:A)*W)]

end MixedDerivatives
