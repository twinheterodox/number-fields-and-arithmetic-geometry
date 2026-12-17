module

public import MockCoefficients.Parts
public import MockCoefficients.Classes

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


namespace Density
open scoped Classical

variable {ι J : Type} {S : Finset ℕ} {A d u m : ℕ}

def away (S : Finset ℕ) (m : ℕ) := ∀ p ∈ S, ¬ p ∣ m

def supported (S : Finset ℕ) (d : ℕ) := ∀ p : ℕ, Nat.Prime p → p ∣ d → p ∈ S

theorem supported.coprime (hd : supported S d) (hm : away S m) : Nat.Coprime d m :=
  Nat.coprime_of_dvd fun p hp he => hm p (hd p hp he)

/-- Coefficients of the oldform obtained by substituting q^d for q. -/
def dilate (a : ArithmeticFunction ℂ) (d n : ℕ) : ℂ :=
  if d ∣ n then a (n / d) else 0

theorem dilate_mul {a : ArithmeticFunction ℂ} (ha : a.IsMultiplicative)
    (hd : supported S d) (hm : away S m) (hu : u.Coprime m) :
    dilate a d (u*m) = dilate a d u * a m := by
  unfold dilate
  simp only [(hd.coprime hm).dvd_mul_right]
  split
  next h =>
    rw [mul_comm u, Nat.mul_div_assoc m h,mul_comm m,
      ha.map_mul_of_coprime (hu.of_dvd_left (Nat.div_dvd_of_dvd h))]
  simp

/-- The data outside the bad primes. Only the tagged indices contribute
to a non-CM class. No relations among the coefficients at bad primes
are required. -/
structure TwistData (S : Finset ℕ) (A : ℕ) (L : ι → Option J) where
  a : ι → ArithmeticFunction ℂ
  d : ι → ℕ
  rep : J → ArithmeticFunction ℂ
  chi : ι → ℕ → ℂ
  mult : ∀ i, (a i).IsMultiplicative
  rep_mult : ∀ j, (rep j).IsMultiplicative
  divides : ∀ i, supported S (d i)
  periodic : ∀ i m m', m ≡ m' [MOD A] → chi i m = chi i m'
  twist : ∀ i j, L i = some j → ∀ m, 0 < m → away S m → a i m = chi i m * rep j m

namespace TwistData
variable {L : ι → Option J} (D : TwistData S A L)
def old (i : ι) (n : ℕ) := dilate (D.a i) (D.d i) n

variable [Fintype ι] (w : ι → ℂ)

def adjust (j : J) (u m : ℕ) := ∑ i, tag L w j i * D.old i u * D.chi i m

theorem adjust_period (j : J) (u : ℕ) {m m' : ℕ} (h : m ≡ m' [MOD A]) :
    D.adjust w j u m = D.adjust w j u m' :=
  sum_congr rfl fun i _ => by rw [D.periodic i m m' h]

theorem split_class (j : J) (h : 0 < m) (hm : away S m) (hu : u.Coprime m) :
    forms D.old L w (u*m) j = D.adjust w j u m * D.rep j m := by
  unfold forms adjust old
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [dilate_mul (D.mult i) (D.divides i) hm hu]
  by_cases hl : L i = some j
  · rw [D.twist i j hl m h hm]
    ring
  simp [tag,hl]

theorem times_one (hs : ∀ p ∈ S, Nat.Prime p) (j : J) (u : ℕ) :
    D.adjust w j u 1 = forms D.old L w u j := by
  have he := D.split_class w j (u := u) (m := 1) Nat.one_pos
    (fun p hp => (hs p hp).not_dvd_one) (Nat.coprime_one_right u)
  simpa only [mul_one,(D.rep_mult j).map_one] using he.symm

theorem transport (hs : ∀ p ∈ S, Nat.Prime p) (j : J)
    (h : 0 < m) (hm : away S m) (hu : u.Coprime m) (hc : m ≡ 1 [MOD A]) :
    forms D.old L w (u*m) j = forms D.old L w u j * D.rep j m := by
  rw [D.split_class w j h hm hu,D.adjust_period w j _ hc,D.times_one w hs]

theorem class_ne (hs : ∀ p ∈ S, Nat.Prime p) (j : J) {n : ℕ} (hn : 0 < n) :
    forms D.old L w n j ≠ 0 ↔ D.adjust w j (part S n) (n / part S n) ≠ 0 ∧
      survives S (D.rep j) n := by
  have he := D.split_class w j (rest_pos hs hn) (fun _ hp => rest_avoids hs hn hp)
    (part_coprime hs hn)
  rw [Nat.mul_div_cancel' (part_dvd_self hs hn)] at he
  rw [he,mul_ne_zero_iff,mult_rest (D.rep_mult j) hs hn]

end TwistData
end Density

end MockCoefficients
