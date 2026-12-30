module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Log

@[expose] public section
namespace Adelic

/-- At all primes except ℓ the excess valuation in a is accounted for by c. -/
def Excess (ℓ c a b : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ ℓ → a.factorization p ≤ b.factorization p + c.factorization p

def cut (a b : ℕ) : ℕ := a / a.gcd b

theorem cut_mul (a b : ℕ) : cut a b * a.gcd b = a := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

theorem cut_dvd (a b : ℕ) : cut a b ∣ a := ⟨a.gcd b,(cut_mul a b).symm⟩

theorem cut_pos {a : ℕ} (ha : 0 < a) (b : ℕ) : 0 < cut a b := Nat.div_gcd_pos_of_pos_left _ ha

theorem cut_cross (a b : ℕ) : cut a b * b = cut b a * a := by
  calc
    _ = cut a b * (cut b a * b.gcd a) := congrArg _ (cut_mul b a).symm
    _ = cut b a * (cut a b * a.gcd b) := by rw [Nat.gcd_comm b a,mul_left_comm]
    _ = _ := by rw [cut_mul]

variable {ℓ c a b : ℕ}

theorem Excess.mul {d a' b' : ℕ} (h : Excess ℓ c a b) (h' : Excess ℓ d a' b')
    (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b')
    (hc : 0 < c) (hd : 0 < d) : Excess ℓ (c*d) (a*a') (b*b') := by
  intro p hp hn
  rw [Nat.factorization_mul ha.ne' ha'.ne',Nat.factorization_mul hb.ne' hb'.ne',
    Nat.factorization_mul hc.ne' hd.ne',Finsupp.add_apply,Finsupp.add_apply,Finsupp.add_apply]
  have := h p hp hn
  have := h' p hp hn
  omega

theorem Excess.cut_bound (h : Excess ℓ c a b) (ha : 0 < a) (hb : 0 < b)
    {p : ℕ} (hp : p.Prime) (hn : p ≠ ℓ) :
    (cut a b).factorization p ≤ c.factorization p := by
  rw [cut,Nat.factorization_div (Nat.gcd_dvd_left _ _),Finsupp.tsub_apply,
    Nat.factorization_gcd ha.ne' hb.ne',Finsupp.inf_apply]
  have := h p hp hn
  omega

theorem Excess.small (h : Excess ℓ c a b) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hl : ¬ ℓ ∣ cut a b) : cut a b ≤ c := by
  apply Nat.le_of_dvd hc
  refine (Nat.factorization_prime_le_iff_dvd (cut_pos ha b).ne' hc.ne').mp ?_
  intro p hp
  by_cases he : p = ℓ
  · subst p; rw [Nat.factorization_eq_zero_of_not_dvd hl]; exact Nat.zero_le _
  exact h.cut_bound ha hb hp he

theorem Excess.bound (h : Excess ℓ c a b) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hl : ¬ ℓ ∣ a) : a ≤ c * b := by
  have hcut := h.small ha hb hc (fun hd => hl (hd.trans (cut_dvd a b)))
  exact (cut_mul a b).symm.le.trans
    (Nat.mul_le_mul hcut (Nat.le_of_dvd hb (Nat.gcd_dvd_right _ _)))

/-- Code a reduced numerator by a bounded integer and a binary-length exponent. -/
theorem Excess.code (h : Excess ℓ c a b) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hl : ℓ.Prime) :
    ∃ u e : ℕ, 0 < u ∧ u ≤ c ∧ e ≤ Nat.log 2 a ∧ (e ≠ 0 → ℓ ∣ a) ∧
      cut a b = u * ℓ^e := by
  let n := cut a b
  let e := n.factorization ℓ
  have hn : 0 < n := cut_pos ha b
  have hd : ℓ^e ∣ n := (hl.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl
  have hp := Nat.pow_pos (n := e) hl.pos
  have hu : 0 < n / ℓ^e := Nat.div_pos (Nat.le_of_dvd hn hd) hp
  refine ⟨n / ℓ^e,e,hu,?_,?_,?_,(Nat.div_mul_cancel hd).symm⟩
  · apply Nat.le_of_dvd hc
    refine (Nat.factorization_prime_le_iff_dvd hu.ne' hc.ne').mp ?_
    intro p hp'
    rw [Nat.factorization_div hd,Finsupp.tsub_apply]
    by_cases he : p = ℓ
    · subst p
      rw [Nat.factorization_pow_self hl,show n.factorization ℓ = e from rfl,Nat.sub_self]
      exact Nat.zero_le _
    · exact (Nat.sub_le _ _).trans (h.cut_bound ha hb hp' he)
  · exact Nat.le_log_of_pow_le (by decide)
      ((Nat.pow_le_pow_left hl.two_le e).trans (Nat.le_of_dvd ha (hd.trans (cut_dvd a b))))
  · intro he
    exact (Nat.dvd_of_factorization_pos he).trans (cut_dvd a b)

theorem small_denominator (h : Excess ℓ c a b) (h' : Excess ℓ c b a)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hl : ℓ.Prime) (hab : b < a) :
    cut b a ≤ c := by
  by_cases hd : ℓ ∣ cut b a
  · have hn : ¬ ℓ ∣ cut a b := by
      intro hd'
      have hco := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left b ha)
      rw [cut,Nat.gcd_comm b a] at hd
      exact hl.not_dvd_one (hco.gcd_eq_one ▸ Nat.dvd_gcd hd' hd)
    refine le_trans ?_ (h.small ha hb hc hn)
    unfold cut
    rw [Nat.gcd_comm b a]
    exact Nat.div_le_div_right hab.le
  exact h'.small hb ha hc hd

/-- The unknown ℓ-adic contribution cancels on at least one side.
The gcd of the cross products divides their small difference. -/
theorem cross_impossible {x y : ℕ} (hx : 1 < x) (hxy : x < y) (hl : ℓ.Prime)
    (hc : 0 < c) (hs : c ≤ x-1)
    (h : Excess ℓ c (x*(y-1)) (y*(x-1))) (h' : Excess ℓ c (y*(x-1)) (x*(y-1))) :
    False := by
  let u := x*(y-1)
  let v := y*(x-1)
  have hv : 0 < v := Nat.mul_pos (by omega) (by omega)
  have he : u + x = v + y := by
    dsimp [u,v]
    rw [Nat.mul_sub,Nat.mul_sub,mul_one,mul_one,mul_comm x y]
    have hh : x ≤ y*x := Nat.le_mul_of_pos_left _ (by omega)
    have ht : y ≤ y*x := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have huv : v < u := by omega
  have hd := small_denominator h h' (hv.trans huv) hv hc hl huv
  have hg : v.gcd u ∣ u-v := Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hg' := Nat.le_of_dvd (Nat.sub_pos_of_lt huv) hg
  have hl' : cut v u * v.gcd u < (x-1) * y := by
    exact Nat.mul_lt_mul_of_le_of_lt (hd.trans hs) (by omega) (by omega)
  rw [cut_mul,mul_comm] at hl'
  exact (lt_irrefl v) hl'

end Adelic
