module

public import MixedDerivatives.Return
public import MixedDerivatives.Product

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset


variable {p N j r a i : ℕ}

theorem fact_lower (hp : p.Prime) (n : ℕ) (hn : n < p^2) :
    multiplicity p n.factorial = n/p := by
  let : Fact p.Prime := ⟨hp⟩
  have h : n / p < p := by rw [Nat.div_lt_iff_lt_mul hp.pos]; rwa [← sq]
  rw [← multiplicity_mul_div_factorial (p := p), multiplicity_factorial_mul,
    multiplicity_eq_zero_of_not_dvd (hp.dvd_factorial.not.mpr (by omega : ¬ p ≤ n / p)),zero_add]

theorem middle_mod (hp : p.Prime) (ho : Odd p) :
    ((p^2-1)/2)%p = (p-1)/2 := by
  have hh : 2*((p-1)/2)+1=p := by obtain ⟨w,hw⟩ := ho; omega
  have he : (p^2-1)/2 = (p-1)/2 + p*((p-1)/2) := by
    have h' : 2*((p-1)/2 + p*((p-1)/2))+1 = p^2 := by
      linear_combination (1+p)*hh
    omega
  rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by have := hp.pos; omega)]

theorem high_digit (hp : p.Prime) (h : N < p) (hj : 0 < j) (hj' : 2*j < N)
    (hr : N < 2*r) (hr' : r < N) (he : j ≡ p*r [MOD N]) (hd : p ∣ j+i*N) :
    (p-1)/2 < i%p := by
  by_contra! h₀
  have hu := avoids p N j r (i%p) hp h hj hj' hr hr' he h₀
  have heq : (↑(i%p) : ZMod p) = ↑i := by simp
  rw [heq, ← Nat.cast_mul,← Nat.cast_add,(CharP.cast_eq_zero_iff _ p _).mpr hd] at hu
  exact hu rfl

theorem single_carry (hp : p.Prime) (ho : Odd p) (hi : i ≤ (p^2-1)/2)
    (hw : (p-1)/2 < i%p) : multiplicity p (((p^2-1)/2).choose i) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let m := (p^2-1)/2
  have hm : m < p^2 := by
    unfold m
    have := pow_pos hp.pos 2
    omega
  have hc := Nat.choose_mul_factorial_mul_factorial hi
  change m.choose i * i.factorial * (m-i).factorial = m.factorial at hc
  have hh := congrArg (multiplicity p) hc
  have hz := (Nat.choose_pos hi).ne'
  rw [Nat.multiplicity_mul (mul_ne_zero hz (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
      Nat.multiplicity_mul hz (Nat.factorial_ne_zero _),fact_lower hp _ (hi.trans_lt hm),
      fact_lower hp _ ((Nat.sub_le ..).trans_lt hm), fact_lower hp _ hm] at hh
  have h1 := Nat.mod_add_div m p
  have h2 := Nat.mod_add_div i p
  have h3 := Nat.mod_add_div (m-i) p
  have h4 := Nat.mod_lt (m-i) hp.pos
  have h5 := Nat.mod_lt i hp.pos
  change i ≤ m at hi
  have h6 : m%p = (p-1)/2 := middle_mod hp ho
  have hd : i/p+(m-i)/p+1 = m/p := by
    have hh₁ : i/p+(m-i)/p < m/p := by
      by_contra! hh₁
      have h₇ := Nat.mul_le_mul_left p hh₁
      rw [mul_add] at h₇
      omega
    have hh₂ : m/p ≤ i/p+(m-i)/p+1 := by
      by_contra! hh₂
      have h₇ := Nat.mul_le_mul_left p hh₂
      rw [Nat.succ_eq_add_one,mul_add,mul_add,mul_add,mul_one] at h₇
      omega
    omega
  rw [← hd] at hh
  exact Nat.add_right_cancel (show multiplicity p (m.choose i) + (i/p+(m-i)/p) =
    1 + (i/p+(m-i)/p) by rw [← add_assoc,hh,add_comm _ 1])


theorem quotient_unit (hp : p.Prime) (ho : Odd p) (hi : i ≤ (p^2-1)/2)
    (hw : (p-1)/2 < i%p) :
    let c := ((p^2-1)/2).choose i
    p ∣ c ∧ ¬p ∣ c/p := by
  intro c
  have hm : multiplicity p c = 1 := single_carry hp ho hi hw
  have hf : FiniteMultiplicity p c :=
    Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, Nat.choose_pos hi⟩
  have hd : p ∣ c := by
    by_contra h
    rw [multiplicity_eq_zero_of_not_dvd h] at hm
    contradiction
  refine ⟨hd, ?_⟩
  rw [Nat.dvd_div_iff_mul_dvd hd,← sq]
  exact hf.not_pow_dvd_of_multiplicity_lt (by omega)

def weight₂ (p i : ℕ) : ZMod p :=
  let m := (p^2-1)/2
  (-1:ZMod p)^(m-i) * ↑(m.choose i / p)

def returnUnit (p N j a : ℕ) : ZMod p := -weight₂ p ((p^2*a-j)/N)

theorem return_index (hp : p.Prime) (h : N < p) (hj : j < N)
    (ha : 1 ≤ a) (ha' : 2*a < N) (he : j ≡ p^2*a [MOD N]) :
    let i := (p^2*a-j)/N
    i ≤ (p^2-1)/2 ∧ j+i*N=p^2*a := by
  intro i
  have hh := lt_of_lt_of_le h (le_self_pow₀ hp.one_lt.le (by decide : (2:ℕ) ≠ 0))
  have h' := Nat.le_mul_of_pos_right (p^2) ha
  have hit : i*N = p^2*a-j := Nat.div_mul_cancel he.dvd'
  refine ⟨?_,by omega⟩
  have hu : 2*i*N < p^2*N := by
    rw [mul_assoc,hit]
    nlinarith [Nat.sub_le (p^2*a) j,Nat.mul_lt_mul_of_pos_left ha' (pow_pos hp.pos 2)]
  have := Nat.lt_of_mul_lt_mul_right hu
  omega

theorem return_unit (hp : p.Prime) (ho : Odd p) (h : N < p) (hj : 0 < j) (hj' : 2*j < N)
    (hr : N < 2*r) (hr' : r < N) (he : j ≡ p*r [MOD N])
    (ha : 1 ≤ a) (ha' : 2*a < N) (hae : r ≡ p*a [MOD N]) :
    returnUnit p N j a ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have h₂ : j ≡ p^2*a [MOD N] := by
    rw [sq,mul_assoc]; exact he.trans (hae.mul_left _)
  obtain ⟨hi,h'⟩ := return_index hp h (by omega : j < N) ha ha' h₂
  have hd : p ∣ j + ((p^2*a-j)/N)*N := by
    rw [h',sq,mul_assoc]; exact dvd_mul_right _ _
  have hw := high_digit hp h hj hj' hr hr' he hd
  have hc := (quotient_unit hp ho hi hw).2
  unfold returnUnit weight₂
  dsimp only
  exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    ((CharP.cast_eq_zero_iff _ p _).not.mpr hc))

theorem long_eleven : returnUnit 11 7 2 1 = 7 := by decide

end MixedDerivatives
