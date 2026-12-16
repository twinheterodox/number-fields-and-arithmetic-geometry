module

public import MixedDerivatives.Lift

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset


variable {S K : Type*} [CommRing S] [Field K] {p N r a : ℕ}
    {D : Derivation ℤ S S} {L : S →+ S} {T : K →+ S} {π : S →+* K}
    {ι : Type*} [Fintype ι] {x z : ι → S}

theorem discrepancy (hp : p.Prime) (ho : Odd p) (u : S) :
    u^p-1-(u-1)^p = -∑ i ∈ (range p).erase 0, bcoef p i * u^i := by
  have h : (u-1)^p = ∑ i ∈ range (p+1), bcoef p i * u^i := by
    rw [sub_eq_add_neg,add_pow]
    apply sum_congr rfl
    intro i _
    unfold bcoef
    ring
  rw [h,sum_range_succ,← add_sum_erase _ _ (mem_range.mpr hp.pos)]
  simp only [bcoef, Nat.sub_zero,Nat.choose_zero_right, Nat.cast_one, mul_one,pow_zero,
    Nat.sub_self,Nat.choose_self,one_mul,ho.neg_one_pow]
  ring

def liftError (N p r : ℕ) (x z v : S) : S :=
  z^p*(x^p)^(r-1)*((z^p)^2*((x^p)^N-1)-1)*(x^(p-1)*v)

theorem expand_error (hp : p.Prime) (ho : Odd p) (x z v : S) (hz : z^2*(x^N-1)=1)
    (hr : 0 < r) :
    liftError N p r x z v = -∑ i ∈ (range p).erase 0,
      bcoef p i * (z^(3*p) * x^(p*r+i*N-1) * v) := by
  have hh : (z^p)^2*((x^p)^N-1)-1 = (z^p)^2*((x^N)^p-1-(x^N-1)^p) := by
    have he : (z^p)^2*(x^N-1)^p = 1 := by
      rw [← pow_mul,mul_comm p, pow_mul,← mul_pow,hz,one_pow]
    rw [mul_sub _ ((x^N)^p-1),he,← pow_mul x p N, mul_comm p N, pow_mul x N p]
  rw [liftError,hh,discrepancy hp ho,mul_neg,mul_sum,mul_neg,mul_sum,neg_mul,sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  have h : p*r+i*N-1 = p*(r-1)+N*i+(p-1) := by
    have := Nat.le_mul_of_pos_right p hr
    rw [Nat.mul_sub,mul_one,mul_comm i N]; have := hp.pos; omega
  rw [h,pow_add,pow_add, pow_mul x p, pow_mul x N, mul_comm 3 p, pow_mul]
  ring

theorem Moment.correction [CharP K p] (m : Moment p D L T π) (hp : p.Prime) (ho : Odd p)
    (hn : Odd N) (hnp : N < p) (hd : testDual N a D π x z) (hz : ∀ t, z t^2*(x t^N-1)=1)
    (hr : 0 < r) (hr' : 2*r < N) (hne : ¬p*r ≡ p^2*a [MOD N]) :
    L (∑ t, liftError N p r (x t) (z t) (D (x t))) = 0 := by
  simp only [fun t => expand_error hp ho (x t) (z t) (D (x t)) (hz t) hr,
    sum_neg_distrib]
  rw [map_neg,neg_eq_zero,sum_comm,map_sum]
  apply sum_eq_zero
  intro i hi
  obtain ⟨hi₀,hi⟩ := mem_erase.mp hi
  have hl := mem_range.mp hi
  have hq : 3*p + 2*((p^2-3*p)/2) = p^2 := by
    have hh : 3 ≤ p := by omega
    have h : 3*p ≤ p^2 := by nlinarith
    obtain ⟨v,hv⟩ := (show Odd (p^2) from ho.pow)
    obtain ⟨u,hu⟩ := ho
    omega
  have hne' : ¬p*r+i*N ≡ p^2*a [MOD N] := fun h =>
    hne ((show p*r ≡ p*r+i*N [MOD N] by simp [Nat.ModEq]).trans h)
  have hs : 2*(p*r+i*N) < (3*p+1)*N := by
    nlinarith [Nat.mul_lt_mul_of_pos_left hr' hp.pos,Nat.mul_le_mul_right N hl.le]
  have hu := m.zeroWeight hp hn hnp hd hz
    (by have := Nat.mul_pos hp.pos hr; omega : 0 < p*r+i*N) hs hne' _ hq
  obtain ⟨b,hb⟩ := hp.dvd_choose_self hi₀ hl
  rw [← mul_sum,integer_coef]
  rw [← nsmul_eq_mul,map_nsmul,nsmul_eq_mul] at hu
  rw [bcoef,hb,Nat.cast_mul,mul_comm (p:S),← mul_assoc,mul_assoc _ (p:S),hu,mul_zero]

end MixedDerivatives
