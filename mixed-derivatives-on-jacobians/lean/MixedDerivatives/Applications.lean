module

public import MixedDerivatives.GenusThree
public import MixedDerivatives.Coefficients

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset


theorem family {A R : Type} [CommRing A] [CommRing R] [IsDomain R] {K : Type} [Field K]
    (p l : ℕ) [CharP K p] (D : ℕ → A) (hp : p.Prime) (hl : 1 ≤ l)
    (hn : 2^(l+2)-1 < p) (he : p ≡ 2 [MOD 2^(l+2)-1])
    (hs : Short p l D (doublingWeights p l)) (hd : (p:A) ∣ D l^p) (v : ℕ) (hv : Long p l D v)
    (T : ℕ → A →+ R) (ρ : R →+* K) (hc : CartierData p l D (doublingWeights p l) T ρ 1)
    (k : ℕ → ℕ) (hr : (p:R) ≠ 0) (hk : ∀ a, ρ a = 0 ↔ (p:R) ∣ a) (hu : (v:K) ≠ 0) :
    Exact p (cost p (range (l+1)) k)
      (T 0 (∏ i ∈ range (l+1), D i ^ (p-1 + k i * (p^(l+2)-1)))) := by
  have : Fact p.Prime := ⟨hp⟩
  have hh : ∀ i ≤ l, (doublingWeights p l i : K) ≠ 0 := by
    intro i hi
    have h₁ := doubling p (l+1) i (by omega) hp hn he (by omega)
    have h₂ := (map_ne_zero_iff (ZMod.castHom (dvd_refl p) K)
      (ZMod.castHom (dvd_refl p) K).injective).mpr h₁
    unfold doublingWeights
    rw [← map_natCast (ZMod.castHom (dvd_refl p) K), ZMod.natCast_zmod_val]
    exact h₂
  have hp3 : 3 ≤ p := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ l+2 by omega)
    omega
  exact (exact_iff p l D _ hp hs hd v hv T ρ 1 hc hp3 k hr hk hh hu).mpr one_ne_zero

theorem eleven {A R : Type} [CommRing A] [CommRing R] [IsDomain R]
    (D : ℕ → A) (hs : Short 11 1 D (fun _ => 10)) (hd : (11:A) ∣ D 1^11)
    (hv : Long 11 1 D 7) (T : A →+ R) (ρ : R →+* ZMod 11)
    (hB : ρ (T (D 1 ^ 10)) = -5) (hr : (11:R) ≠ 0)
    (hk : ∀ a, ρ a = 0 ↔ (11:R) ∣ a) (k m : ℕ) :
    let x := T (D 0 ^ (11 + k*1330) * D 1 ^ (9 + m*1330))
    Exact 11 (k*11 + m*121) x ∧
      ∃ y : R, x = (11:R)^(k*11 + m*121) * y ∧ ρ y = 5 * 4^(k+m) := by
  have hd' : ((11:ℕ):A) ∣ D 1^11 := by simpa using hd
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨y,hy,he⟩ := genus_three (K := ZMod 11) 11 D _ (by decide) hs hd' 7 hv T ρ 5 hB
    1 k m (by decide) (by decide)
  norm_num at hy he
  have h₁ : (-10:ZMod 11) * 5 = 5 := by decide
  have h₂ : (7:ZMod 11) * 10 = 4 := by decide
  have h₃ : ρ y = 5 * 4^(k+m) := by
    rw [← h₁, ← h₂]; convert he using 1; ring
  have h₄ := (value 11 (k*11+m*121) ρ (by simpa using hr) (by simpa using hk) y).mpr
    (by rw [h₃]; exact mul_ne_zero (by decide) (pow_ne_zero _ (by decide)))
  norm_num at h₄
  exact ⟨by rw [hy]; exact h₄,y,hy,h₃⟩

end MixedDerivatives
