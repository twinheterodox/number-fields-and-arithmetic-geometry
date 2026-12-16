module

public import MixedDerivatives.Moment

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset


variable {S K : Type*} [CommRing S] [Field K] {p : ℕ}
    {D : Derivation ℤ S S} {L : S →+ S} {T : K →+ S} {π : S →+* K}
    {ι : Type*} [Fintype ι] {N a e u : ℕ} {x z : ι → S}

theorem integer_coef (L : S →+ S) (n i : ℕ) (v : S) :
    L (bcoef n i * v) = bcoef n i * L v := by
  have hb : (bcoef n i : S) = (((-1:ℤ)^(n-i) * (n.choose i:ℤ)) : ℤ) := by
    simp [bcoef]
  rw [hb,← zsmul_eq_mul,map_zsmul,zsmul_eq_mul]

theorem Moment.zeroMonomial [CharP K p] (m : Moment p D L T π) (hp : p.Prime)
    (hn : Odd N) (hnp : N < p) (hd : testDual N a D π x z)
    (he : 0 < e) (hs : 2*e < (p^2+1)*N) (hne : ¬e ≡ p^2*a [MOD N]) :
    L (p * ∑ t, z t^(p^2) * x t^(e-1) * D (x t)) = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [mul_sum,map_sum]
  simp only [m.select _ _ _ he]
  by_cases h : p^2 ∣ e
  · have hpos := pow_pos hp.pos 2
    have hb := Nat.div_pos (Nat.le_of_dvd he h) hpos
    have hh : 2*(e/p^2) < N := by
      obtain ⟨g,hg⟩ := hn
      by_contra! hl
      have hu := Nat.mul_le_mul_right (p^2) (show N+1 ≤ 2*(e/p^2) by omega)
      have hm := Nat.div_mul_cancel h
      rw [mul_assoc,hm] at hu
      nlinarith [Nat.le_mul_of_pos_right p hp.pos]
    have he' : e/p^2 ≠ a := fun h' => hne (by rw [← h',Nat.mul_div_cancel' h])
    simp only [ite_eq_left h]
    rw [← map_sum]
    have hsum (f : ι → K) : ∑ t, f t^(p^2) = (∑ t, f t)^(p^2) := by
      simp only [pow_two,pow_mul,sum_pow_char]
    rw [hsum,hd _ hb hh,ite_eq_right he',zero_pow (pow_ne_zero 2 hp.ne_zero),map_zero]
  simp [h]

theorem expand_z (N e u b : ℕ) (x z v : S) (hz : z^2 * (x^N-1) = 1) (he : 0 < e) :
    z^u * x^(e-1) * v = ∑ i ∈ range (b+1),
      bcoef b i * (z^(u+2*b) * x^(e+i*N-1) * v) := by
  have hh : z^(u+2*b) * (x^N-1)^b = z^u := by
    rw [pow_add,pow_mul,mul_assoc,← mul_pow,hz,one_pow,mul_one]
  conv => lhs; lhs; lhs; rw [← hh]
  rw [sub_eq_add_neg,add_pow,mul_sum,sum_mul,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [show e+i*N-1=e-1+N*i by rw [mul_comm i];omega,pow_add,pow_mul]
  unfold bcoef
  ring

theorem Moment.zeroWeight [CharP K p] (m : Moment p D L T π) (hp : p.Prime)
    (hn : Odd N) (hnp : N < p) (hd : testDual N a D π x z) (hz : ∀ t, z t^2 * (x t^N-1) = 1)
    (he : 0 < e) (hs : 2*e < (u+1)*N) (hne : ¬e ≡ p^2*a [MOD N])
    (b : ℕ) (hub : u+2*b=p^2) :
    L (p * ∑ t, z t^u * x t^(e-1) * D (x t)) = 0 := by
  simp only [fun t => expand_z N e u b (x t) (z t) (D (x t)) (hz t) he, hub]
  rw [sum_comm,mul_sum,map_sum]
  refine sum_eq_zero fun i hi => ?_
  rw [← mul_sum,mul_left_comm,integer_coef]
  have hh : 2*(e+i*N) < (p^2+1)*N := by
    have := Nat.mul_le_mul_right N (show i ≤ b from Nat.le_of_lt_succ (mem_range.mp hi))
    rw [← hub]; nlinarith
  have h : ¬e+i*N ≡ p^2*a [MOD N] := by
    intro hu
    exact hne ((show e ≡ e+i*N [MOD N] by simp [Nat.ModEq]).trans hu)
  rw [m.zeroMonomial hp hn hnp hd (by omega) hh h,mul_zero]


theorem z_differential (D : Derivation ℤ S S) (x z : S)
    (hz : z^2 * (x^N-1) = 1) :
    2 * D z = - (z^3 * ((N:S) * x^(N-1) * D x)) := by
  have h := congrArg D hz
  rw [Derivation.leibniz,map_sub,Derivation.map_one_eq_zero,sub_zero,Derivation.leibniz_pow,
    Derivation.leibniz_pow] at h
  simp only [smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,show 2-1=1 by decide,pow_one] at h
  linear_combination z*h - 2*D z*hz

theorem integrated (D : Derivation ℤ S S) (x z : S) (hz : z^2 * (x^N-1) = 1)
    (hp : 0 < p) (hn : 0 < N) :
    2 * D (z^p * x^e) =
      (2*e:S) * (z^p * x^(e-1) * D x) -
      (N:S) * (p * (z^(p+2) * x^(e+N-1) * D x)) := by
  rw [Derivation.leibniz, Derivation.leibniz_pow,Derivation.leibniz_pow,
    show e+N-1=e+(N-1) by omega, pow_add x,
    show z^(p+2)=z^(p-1)*z^3 by rw [← pow_add,show p-1+3=p+2 by omega]]
  simp only [smul_eq_mul,nsmul_eq_mul]
  linear_combination (p:S)*x^e*z^(p-1)*z_differential D x z hz

theorem Moment.zeroRegular [CharP K p] (m : Moment p D L T π) (hp : p.Prime) (ho : Odd p)
    (hn : Odd N) (hnp : N < p) (hd : testDual N a D π x z) (hz : ∀ t, z t^2 * (x t^N-1) = 1)
    (he : 0 < e) (hs : 2*e < p*N) (hne : ¬e ≡ p^2*a [MOD N]) (hu : ¬p ∣ e) :
    L (∑ t, z t^p * x t^(e-1) * D (x t)) = 0 := by
  have h₃ : 3 ≤ p := by obtain ⟨u,hu⟩ := ho; have := hp.two_le; omega
  have h₀ : p+2+2*((p^2-(p+2))/2)=p^2 := by
    have ho' : Odd (p^2) := ho.pow
    obtain ⟨u,hu⟩ := ho
    obtain ⟨v,hv⟩ := ho'
    have : p+2 ≤ p^2 := by nlinarith
    omega
  have hne' : ¬e+N ≡ p^2*a [MOD N] := fun h =>
    hne ((show e ≡ e+N [MOD N] by simp [Nat.ModEq]).trans h)
  have hh := m.zeroWeight hp hn hnp hd hz (by omega : 0 < e+N)
    (by nlinarith : 2*(e+N)<(p+2+1)*N) hne' _ h₀
  have heq := congrArg L (sum_congr (s₁ := univ) rfl
    (fun t _ => integrated (e := e) D (x t) (z t) (hz t) hp.pos (by nlinarith : 0 < N)))
  rw [sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum,← map_sum,map_sub] at heq
  have h₂ : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) h₃
  apply m.cancel hp (hp.dvd_mul.not.mpr (not_or_intro h₂ hu))
  have hL (n : ℕ) (u : S) : L ((n:S)*u) = (n:S)*L u := by
    rw [← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]
  rw [Nat.cast_mul,Nat.cast_ofNat]
  rw [show (2:S) = ((2:ℕ):S) by simp,hL,hL,hh,mul_zero,sub_zero, ← Nat.cast_mul, hL,
    map_sum L] at heq
  simp only [m.exactForm,mul_zero,Nat.cast_mul,Nat.cast_ofNat] at heq
  rw [map_sum]
  exact heq.symm

end MixedDerivatives
