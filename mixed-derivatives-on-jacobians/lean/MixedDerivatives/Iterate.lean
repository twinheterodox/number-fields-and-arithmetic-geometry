module

public import MixedDerivatives.Bounds

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset


theorem iterate {A : Type} [CommRing A] (p R b q : ℕ) (D u : A) (hr : 2 ≤ R)
    (hb : 0 < b) (hq : q = R*b) (hd : (p:A) ∣ D^R) (hs : Step p q b D u)
    (n k : ℕ) (hn : 2 ≤ n) :
    ∃ W : A, D^(n + k*(q-1)) = (p:A)^(k*b) * (u^k * D^n + p * W) := by
  have hq' : 2 ≤ q := by nlinarith
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨W,hW⟩ := ih
    have h : k*b*(q-1) < b*(n-1 + k*(q-1)) := by
      rw [mul_add, mul_comm k b, mul_assoc]
      exact lt_add_of_pos_left _ (Nat.mul_pos hb (by omega))
    obtain ⟨Y,hY⟩ := lower p R b q D u hr hb hq hd hs _ _ h
    obtain ⟨V,hV⟩ := hs
    use u*W + V*Y
    have e : D^(n + (k+1)*(q-1)) =
        (p:A)^b*u*D^(n+k*(q-1)) + (p:A)^(b+1)*V*D^(n-1+k*(q-1)) := by
      rw [show n+(k+1)*(q-1) = q+(n-1+k*(q-1)) by rw [Nat.succ_mul]; omega, pow_add, hV]
      have hh : D^(n+k*(q-1)) = D*D^(n-1+k*(q-1)) := by
        rw [← pow_succ', show n-1+k*(q-1)+1=n+k*(q-1) by omega]
      rw [hh]; ring
    rw [e, hW, hY, Nat.succ_mul k b, pow_add (p:A) (k*b) b, pow_succ (p:A) b, pow_succ u]
    ring

end MixedDerivatives
