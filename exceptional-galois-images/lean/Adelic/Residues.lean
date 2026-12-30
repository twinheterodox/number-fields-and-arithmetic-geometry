module

public import Adelic.Moment
public import Adelic.Counting

@[expose] public section
noncomputable section
namespace Adelic.Sieve
open Finset Filter

variable {q : ℕ}

def Hit (R : Finset (ZMod q)) (x : ℚ) : Prop :=
  ¬ q ∣ x.den ∧ ∃ z ∈ R, (x.num : ZMod q) = z * x.den

def centered (R : Finset (ZMod q)) (z : ZMod q) : ℝ :=
  (R.card : ℝ) / q - if z ∈ R then 1 else 0

theorem zero [NeZero q] (R : Finset (ZMod q)) : ∑ z, centered R z = 0 := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  simp only [centered,sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,sum_boole]
  rw [show univ.filter (fun z => z ∈ R) = R by ext; simp,mul_div_cancel₀ _ hq,sub_self]

theorem bounded [NeZero q] (R : Finset (ZMod q)) (z : ZMod q) : |centered R z| ≤ 1 := by
  have hp : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have h : (R.card : ℝ)/q ≤ 1 := by
    rw [div_le_iff₀ hp,one_mul]
    exact_mod_cast card_le_univ R |>.trans (ZMod.card q).le
  have h' : 0 ≤ (R.card : ℝ)/q := by positivity
  unfold centered
  rw [abs_le]
  split <;> constructor <;> linarith

def rearrange (s : Bool) (b : ℕ) (h : b.Coprime q) : Equiv.Perm (ZMod q) :=
  let u := ZMod.unitOfCoprime b h
  (if s then Equiv.refl _ else Equiv.neg _).trans
    { toFun := fun z => z * ↑u⁻¹
      invFun := fun z => z * ↑u
      left_inv := fun z => by simp [mul_assoc]
      right_inv := fun z => by simp [mul_assoc] }

theorem rearranged (s : Bool) (b : ℕ) (h : b.Coprime q) (m : ℕ) :
    (withSign s m : ZMod q) = rearrange s b h m * b := by
  have h' : (↑(ZMod.unitOfCoprime b h)⁻¹ : ZMod q) * b = 1 := by
    have he := (ZMod.unitOfCoprime b h).inv_val
    rw [ZMod.coe_unitOfCoprime] at he
    exact he
  cases s <;> simp [rearrange,withSign,mul_assoc,h']

theorem lost {b K : ℕ} (s : Bool) (h : b.Coprime q) (hp : q.Prime)
    (R : Finset (ZMod q)) (hc : q ≤ K*R.card)
    (x : ℚ) (hx : x.den = b) (hs : withSign s x.num.natAbs = x.num) (hm : ¬ Hit R x) :
    1 ≤ (K:ℝ)*centered R (rearrange s b h x.num.natAbs) := by
  have hn : rearrange s b h x.num.natAbs ∉ R := by
    intro hr
    apply hm
    rw [Hit,hx]
    exact ⟨hp.coprime_iff_not_dvd.mp h.symm,_,hr,
      (congrArg (fun a : ℤ => (a : ZMod q)) hs.symm).trans (rearranged s b h _)⟩
  rw [centered,ite_eq_right hn,sub_zero,← mul_div_assoc,le_div_iff₀ (by exact_mod_cast hp.pos :
    (0:ℝ) < q),one_mul]
  exact_mod_cast hc

theorem factors {b N : ℕ} (hb : 0 < b) (hn : b ≤ N) :
    b.primeFactors.card < bits N := by
  have h : 2^b.primeFactors.card ≤ b := calc
    _ = ∏ _p ∈ b.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ b.primeFactors, p :=
      prod_le_prod (fun _ hp => (Nat.mem_primeFactors.mp hp).1.two_le)
    _ ≤ b := Nat.le_of_dvd hb (Nat.prod_primeFactors_dvd b)
  exact lt_of_not_ge (fun he => (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 2) he))
    (h.trans_lt (hn.trans_lt (below_bits N))))

/-- Delete the primes dividing the fixed denominator, then apply the CRT
second moment to one row of signed numerators. -/
theorem row {K T Q N b : ℕ} (s : Bool) (hb : 0 < b) (hn : b ≤ N)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ p ≤ Q)
    (R : ∀ p ∈ P, Finset (ZMod p)) (hc : ∀ p, ∀ h : p ∈ P, p ≤ K*(R p h).card)
    (hm : 2*K^2*T + bits N ≤ P.card) (hl : 2*K^2*T*Q^2 ≤ N) :
    ∃ A : Finset ℕ, A.card*T ≤ N+1 ∧ ∀ x : ℚ, x.den = b →
      withSign s x.num.natAbs = x.num → x.num.natAbs ≤ N →
      (∀ p, ∀ h : p ∈ P, ¬Hit (R p h) x) → x.num.natAbs ∈ A := by
  classical
  let U := P \ b.primeFactors
  have hU (i : U) := mem_sdiff.mp i.property
  let p (i : U) := i.val
  have prime (i : U) : (p i).Prime := (hp i (hU i).1).1
  have cop (i : U) : b.Coprime (p i) := by
    apply Nat.Coprime.symm
    exact (prime i).coprime_iff_not_dvd.mpr fun he =>
      (hU i).2 (Nat.mem_primeFactors.mpr ⟨prime i,he,hb.ne'⟩)
  have : ∀ i, NeZero (p i) := fun i => ⟨(prime i).ne_zero⟩
  let f (i : U) (z : ZMod (p i)) := centered (R (p i) (hU i).1) (rearrange s b (cop i) z)
  have hz (i : U) : ∑ z, f i z = 0 :=
    (Equiv.sum_comp (rearrange s b (cop i)) (centered (R (p i) (hU i).1))).trans (zero _)
  have hs : 2*K^2*T < Fintype.card U := by
    rw [Fintype.card_coe]
    have hh : P.card ≤ U.card + b.primeFactors.card := card_le_card_sdiff_add_card
    have := factors hb hn
    omega
  refine ⟨(range (N+1)).filter (fun n => ∀ i, 1 ≤ (K:ℝ)*f i n),?_,?_⟩
  · exact missed p f (fun i => (hp i (hU i).1).2)
      (fun i j h => (Nat.coprime_primes (prime i) (prime j)).mpr (fun e => h (Subtype.ext e)))
      hz (fun i z => bounded _ _) (Nat.zero_lt_of_lt hs) hs.le (Nat.le_succ_of_le hl)
      _ (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
  · intro x hx ha he hr
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le he),fun i =>
      lost s (cop i) (prime i) _ (hc _ (hU i).1) x hx ha (hr _ (hU i).1)⟩

end Adelic.Sieve
