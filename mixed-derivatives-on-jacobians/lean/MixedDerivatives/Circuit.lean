module

public import MixedDerivatives.Ends

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset


theorem full_turn {A : Type} [CommRing A] (p l : ℕ) (D : ℕ → A) (H : ℕ → ℕ)
    (hp : p.Prime) (hs : Short p l D H) (hd : (p:A) ∣ D l^p)
    (v : ℕ) (hv : Long p l D v) (i : ℕ) (hi : i ≤ l) :
    ∃ u : ℕ, (u:ZMod p) = multiplier p l H v ∧
      Step p (p^(l+2)) (p^(i+1)) (D i) (u:A) := by
  obtain ⟨a,ha,U,hU⟩ := forward p l D H hp hs hd i hi
  obtain ⟨c,hc,W,hW⟩ := around p l D H hp hs v hv i hi
  refine ⟨a*c,?_, (a:A)*W+U,?_⟩
  · rw [Nat.cast_mul, ha, hc, multiplier, ← prod_range_mul_prod_Ico _ hi]; ring
  · rw [sub_eq_iff_eq_add.mp hU, hW, Nat.cast_mul, pow_succ (p:A) (p^(i+1))]
    ring

theorem axis {A : Type} [CommRing A] (p l : ℕ) (D : ℕ → A) (H : ℕ → ℕ)
    (hp : p.Prime) (hs : Short p l D H) (hd : (p:A) ∣ D l^p)
    (v : ℕ) (hv : Long p l D v) (i : ℕ) (hi : i ≤ l) (n k : ℕ) (hn : 2 ≤ n) :
    ∃ (a : ℕ) (W : A), (a:ZMod p) = (multiplier p l H v)^k ∧
      D i ^ (n + k*(p^(l+2)-1)) = (p:A)^(k*p^(i+1)) * ((a:A) * D i ^ n + p * W) := by
  obtain ⟨u,hu,hstep⟩ := full_turn p l D H hp hs hd v hv i hi
  have hh : 2 ≤ p^(l+1-i) := hp.two_le.trans (le_self_pow₀ hp.one_lt.le (by omega))
  have he : p^(l+2) = p^(l+1-i)*p^(i+1) := by
    rw [← pow_add, show l+1-i+(i+1)=l+2 by omega]
  obtain ⟨W,hW⟩ := iterate p _ _ _ _ _ hh (pow_pos hp.pos _) he
    (restricted p l D H hp hs hd i hi) hstep n k hn
  exact ⟨u^k,W,by rw [Nat.cast_pow,hu],by rw [Nat.cast_pow,hW]⟩

end MixedDerivatives
