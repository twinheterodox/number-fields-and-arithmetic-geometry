module

public import MixedDerivatives.Carry
public import MixedDerivatives.Residue

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset


variable {S K : Type*} [CommRing S] [Field K] {p : ℕ}

structure Moment (p : ℕ) (D : Derivation ℤ S S) (L : S →+ S) (T : K →+ S)
    (π : S →+* K) : Prop where
  square : (p:S)^2 = 0
  exactForm : ∀ f : S, L (D f) = 0
  select : ∀ (x z : S) (e : ℕ), 0 < e →
    L (p * (z^(p^2) * x^(e-1) * D x)) =
      if p^2 ∣ e then T ((π z * π x^(e/(p^2)-1) * π (D x))^(p^2)) else 0

variable {D : Derivation ℤ S S} {L : S →+ S} {T : K →+ S} {π : S →+* K}

theorem Moment.cancel (m : Moment p D L T π) (hp : p.Prime)
    {e : ℕ} (he : ¬p ∣ e) {f : S} (h : (e:S) * f = 0) : f = 0 := by
  have hc := (hp.coprime_iff_not_dvd.mpr he).pow_left 2
  have hh := congrArg (fun i : ℤ => (i:S) * f) (Nat.gcd_eq_gcd_ab (p^2) e)
  rw [hc.gcd_eq_one] at hh
  simpa [m.square,add_mul,mul_right_comm _ _ f,h] using hh

theorem Moment.exactTerm (m : Moment p D L T π) (hp : p.Prime)
    (x z : S) {e : ℕ} (he : ¬p ∣ e) :
    L (z^(p^2) * x^(e-1) * D x) = 0 := by
  apply m.cancel hp he
  have hh := m.exactForm (z^(p^2)*x^e)
  rw [Derivation.leibniz,Derivation.leibniz_pow,Derivation.leibniz_pow,smul_eq_mul,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_pow,m.square,
    zero_mul,mul_zero,add_zero] at hh
  rw [← nsmul_eq_mul,← map_nsmul,nsmul_eq_mul]
  convert hh using 2
  ring

variable [CharP K p]

theorem Moment.digit (m : Moment p D L T π) (hp : p.Prime) (ho : Odd p)
    (x z : S) {e i : ℕ} (he : 0 < e) (hi : i ≤ (p^2-1)/2)
    (hw : (p-1)/2 < i%p) :
    L (bcoef ((p^2-1)/2) i * (z^(p^2) * x^(e-1) * D x)) =
      if p^2 ∣ e then T (ZMod.castHom (dvd_refl p) K (weight₂ p i) *
        (π z * π x^(e/(p^2)-1) * π (D x))^(p^2)) else 0 := by
  let a := (p^2-1)/2
  let v : ℤ := (-1:ℤ)^(a-i) * ((a.choose i / p : ℕ) : ℤ)
  have hc : (bcoef a i : S) = (v:S)*p := by
    have h : a.choose i / p * p = a.choose i := Nat.div_mul_cancel (quotient_unit hp ho hi hw).1
    unfold bcoef v
    simp only [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast]
    rw [mul_assoc,← Nat.cast_mul,h]
  have hd : ZMod.castHom (dvd_refl p) K (weight₂ p i) = (v:K) := by
    simp only [v,a,weight₂,map_mul,map_pow,map_neg,map_one,map_natCast,Int.cast_mul,
      Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast]
  rw [hc,mul_assoc,← zsmul_eq_mul,map_zsmul,m.select x z e he,hd]
  split
  · rw [← map_zsmul,zsmul_eq_mul]
  · rw [smul_zero]


variable {ι : Type*} [Fintype ι] {N j a r i : ℕ}
    {x z : ι → S}

def testDual (N a : ℕ) (D : Derivation ℤ S S) (π : S →+* K) (x z : ι → S) : Prop :=
  ∀ u : ℕ, 1 ≤ u → 2*u < N →
    (∑ t, π (z t) * π (x t)^(u-1) * π (D (x t))) = if u = a then 1 else 0

theorem Moment.pick (m : Moment p D L T π) (hp : p.Prime) (ho : Odd p) (hn : N < p)
    (hn' : Odd N) (hj : 0 < j) (hj' : 2*j < N)
    (hr : N < 2*r) (hr' : r < N) (he : j ≡ p*r [MOD N])
    (hd : testDual N a D π x z) (hi : i ≤ (p^2-1)/2) :
    (∑ t, L (bcoef ((p^2-1)/2) i *
      (z t^(p^2) * x t^(j+i*N-1) * D (x t)))) =
    if j+i*N = p^2*a then T (ZMod.castHom (dvd_refl p) K (weight₂ p i)) else 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have hp₂ : N < p^2 := hn.trans_le (le_self_pow₀ hp.one_lt.le (by decide))
  by_cases h : p ∣ j+i*N
  · have hw := high_digit hp hn hj hj' hr hr' he h
    simp only [m.digit hp ho _ _ (by omega : 0 < j+i*N) hi hw]
    by_cases h₂ : p^2 ∣ j+i*N
    · have hi' := index_small hp₂ hn' (by omega : j < N) hj hi h₂
      have he' : (j+i*N)/p^2 = a ↔ j+i*N = p^2*a :=
        ⟨fun h => by rw [← h,Nat.mul_div_cancel' h₂],
         fun h => by rw [h,Nat.mul_div_cancel_left _ (pow_pos hp.pos 2)]⟩
      simp only [ite_eq_left h₂]
      rw [← map_sum,← mul_sum]
      have hsum (f : ι → K) : ∑ t, f t^(p^2) = (∑ t, f t)^(p^2) := by
        simp only [pow_two, pow_mul, sum_pow_char]
      rw [hsum,hd _ hi'.1 hi'.2]
      simp only [he']
      split <;> simp [hp.ne_zero]
    · have he' : j+i*N ≠ p^2*a := fun e => h₂ ⟨_, e⟩
      simp [h₂,he']
  · have he' : j+i*N ≠ p^2*a := by
      intro e
      rw [e,sq,mul_assoc] at h
      exact h (dvd_mul_right _ _)
    rw [ite_eq_right he']
    apply sum_eq_zero
    intro t _
    have h₀ := m.exactTerm hp (x t) (z t) h
    let k := (p^2-1)/2
    have hb : (bcoef k i : S) = (((-1:ℤ)^(k-i) * (k.choose i:ℤ)) : ℤ) := by
      simp [bcoef]
    rw [hb,← zsmul_eq_mul,map_zsmul,h₀,smul_zero]

theorem Moment.returning (m : Moment p D L T π) (hp : p.Prime) (ho : Odd p)
    (hn : N < p) (hn' : Odd N) (hj : 0 < j) (hj' : 2*j < N)
    (hr : N < 2*r) (hr' : r < N) (he : j ≡ p*r [MOD N])
    (ha : 1 ≤ a) (ha' : 2*a < N) (hae : r ≡ p*a [MOD N])
    (hz : ∀ t, z t^2 * (x t^N-1) = 1) (hd : testDual N a D π x z) :
    L (traceForm x z j (D ∘ x)) = -T (ZMod.castHom (dvd_refl p) K (returnUnit p N j a)) := by
  have h₂ : j ≡ p^2*a [MOD N] := by
    rw [sq,mul_assoc]; exact he.trans (hae.mul_left _)
  obtain ⟨hi,hi'⟩ := return_index hp hn (by omega : j < N) ha ha' h₂
  unfold traceForm
  simp only [fun t => numerator (x t) (z t) (hz t) (show Odd (p^2) from ho.pow) hj,Function.comp_apply,
    sum_mul,map_sum,mul_assoc (bcoef _ _)]
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl (fun i h => m.pick hp ho hn hn' hj hj' hr hr' he hd
    (Nat.le_of_lt_succ (mem_range.mp h)))) ?_
  rw [sum_eq_single_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hi)),ite_eq_left hi']
  · rw [returnUnit,map_neg,map_neg,neg_neg]
  intro i _ hne
  exact ite_eq_right (fun e => hne (Nat.eq_of_mul_eq_mul_right (by omega : 0 < N)
    (Nat.add_left_cancel (e.trans hi'.symm))))

end MixedDerivatives
