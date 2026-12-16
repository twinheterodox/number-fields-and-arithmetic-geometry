module

public import MixedDerivatives.Discrepancy

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset


variable {S K : Type*} [CommRing S] [Field K] {p N r a j : ℕ}
    {D : Derivation ℤ S S} {L : S →+ S} {T : K →+ S} {π : S →+* K}
    {ι : Type*} [Fintype ι] {x z : ι → S}

structure SecondPath (p N : ℕ) (D : Derivation ℤ S S) (L : S →+ S) (x z : ι → S) where
  X : ι → S
  Z : ι → S
  Y : ι → S
  H : ι → S
  J : ι → S
  curve : ∀ t, Z t ^ 2 * (X t ^ N-1) = 1
  motion : ∀ t, D (X t) = p * Y t
  first : ∀ t, x t ^ p = X t + p * H t
  second : ∀ t, z t ^ p = Z t + p * J t
  tangent : ∀ t, x t ^ (p-1) * D (x t) = Y t + D (H t)
  low : ∀ r : ℕ, 0 < r → 2*r < N → L (traceForm X Z r Y) = 0

variable [CharP K p]

theorem Moment.zeroMultiple (m : Moment p D L T π) (hp : p.Prime) (ho : Odd p)
    (hn : Odd N) (hnp : N < p) (hd : testDual N a D π x z) (hz : ∀ t, z t^2*(x t^N-1)=1)
    (f : SecondPath p N D L x z) (hr : 0 < r) (hr' : 2*r < N)
    (hne : ¬p*r ≡ p^2*a [MOD N]) :
    L (∑ t, z t^p * x t^(p*r-1) * D (x t)) = 0 := by
  have hh := m.correction hp ho hn hnp hd hz hr hr' hne
  unfold liftError at hh
  rw [map_sum] at hh
  have he := sum_congr (s₁ := univ) rfl (fun t _ =>
    m.compare hp ho _ _ _ _ _ _ _ _ (f.curve t) (f.motion t) (f.first t)
      (f.second t) (f.tangent t) (r-1))
  have heq (t : ι) : z t^p * (x t^p)^(r-1) * (x t^(p-1)*D (x t)) =
      z t^p * x t^(p*r-1) * D (x t) := by
    rw [← pow_mul,← mul_assoc, mul_assoc (z t^p) (x t^(p*(r-1))) (x t^(p-1)),← pow_add,
      show p*(r-1)+(p-1)=p*r-1 by
        rw [Nat.mul_sub,mul_one]; have := Nat.le_mul_of_pos_right p hr; have := hp.pos; omega]
  simp only [heq] at he
  have hl := f.low r hr hr'
  unfold traceForm at hl
  rw [hh,← mul_sum,sum_sub_distrib,← map_sum,← map_sum,hl,sub_zero] at he
  exact m.twice_cancel hp ho he

theorem Moment.other (m : Moment p D L T π) (hp : p.Prime) (ho : Odd p)
    (hn : Odd N) (hnp : N < p) (hd : testDual N a D π x z) (hz : ∀ t, z t^2*(x t^N-1)=1)
    (f : SecondPath p N D L x z) (hj : 0 < j) (hj' : 2*j < N)
    (hne : ¬j ≡ p^2*a [MOD N]) :
    L (traceForm x z j (D ∘ x)) = 0 := by
  unfold traceForm
  simp only [fun t => numerator (x t) (z t) (hz t) ho hj,Function.comp_apply,
    sum_mul,mul_assoc (bcoef _ _)]
  rw [sum_comm,map_sum]
  apply sum_eq_zero
  intro i hi
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [← mul_sum,integer_coef]
  have he : ¬ j+i*N ≡ p^2*a [MOD N] := fun h =>
    hne ((show j ≡ j+i*N [MOD N] by simp [Nat.ModEq]).trans h)
  suffices h : L (∑ t, z t^p * x t^(j+i*N-1) * D (x t)) = 0 by rw [h,mul_zero]
  by_cases hv : p ∣ j+i*N
  · have hb := index_small hnp hn (by omega) hj hi' hv
    have ht := m.zeroMultiple hp ho hn hnp hd hz f hb.1 hb.2
      (by rwa [Nat.mul_div_cancel' hv])
    rwa [Nat.mul_div_cancel' hv] at ht
  have hs : 2*(j+i*N) < p*N := by
    have := Nat.mul_le_mul_right N (show 2*i+1 ≤ p by omega)
    nlinarith
  exact m.zeroRegular hp ho hn hnp hd hz (by omega) hs he hv


theorem Moment.all_weights (m : Moment p D L T π) (hp : p.Prime) (ho : Odd p)
    (hn : Odd N) (hnp : N < p) (hd : testDual N a D π x z) (hz : ∀ t, z t^2*(x t^N-1)=1)
    (f : SecondPath p N D L x z) (hj : 0 < j) (hj' : 2*j < N)
    (hr : N < 2*r) (hr' : r < N) (he : j ≡ p*r [MOD N])
    (ha : 1 ≤ a) (ha' : 2*a < N) (hae : r ≡ p*a [MOD N]) (i : ℕ)
    (hi : 1 ≤ i) (hi' : 2*i < N) :
    L (traceForm x z i (D ∘ x)) =
      if i = j then -T (ZMod.castHom (dvd_refl p) K (returnUnit p N j a)) else 0 := by
  split
  next e =>
    subst i
    exact m.returning hp ho hnp hn hj hj' hr hr' he ha ha' hae hz hd
  next e =>
    apply m.other hp ho hn hnp hd hz f hi hi'
    intro h
    have hh : j ≡ p^2*a [MOD N] := by
      rw [sq,mul_assoc]; exact he.trans (hae.mul_left _)
    exact e (by simpa only [Nat.ModEq, Nat.mod_eq_of_lt (by omega : i<N),
      Nat.mod_eq_of_lt (by omega : j<N)] using h.trans hh.symm)

end MixedDerivatives
