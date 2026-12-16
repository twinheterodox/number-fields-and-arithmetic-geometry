module

public import MixedDerivatives.RationalForm

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset


variable {K : Type*} [Field K] {p N g l : ℕ} {x z : Fin g → K}

structure Tower (p N l : ℕ) (x z : Fin g → K) (s : ℕ → ℕ)
    (E : ℕ → Derivation ℤ K K) : Prop extends Chart N x z where
  prime : p.Prime
  odd : Odd p
  large : N < p
  positive : ∀ i ≤ l+1, 1 ≤ s i
  hol : ∀ i ≤ l, 2 * s i < N
  pole : N < 2 * s (l+1)
  bound : s (l+1) < N
  next : ∀ i ≤ l, s (i+1) ≡ p * s i [MOD N]
  basis : ∀ i ≤ l, dual N (s i) x z (E i)

variable {s : ℕ → ℕ} {E : ℕ → Derivation ℤ K K} [CharP K p]

def hwt (K : Type*) [Field K] (p N : ℕ) [CharP K p] (s : ℕ → ℕ) (i : ℕ) :=
  ZMod.castHom (dvd_refl p) K (coeff p N (s (i+1)) (s i))

theorem Tower.unit (t : Tower p N l x z s E) {i : ℕ} (hi : i ≤ l) :
    hwt K p N s i ≠ 0 := by
  let : Fact p.Prime := ⟨t.prime⟩
  have hb : s (i+1) < N := by
    by_cases he : i = l
    · rw [he]; exact t.bound
    have := t.hol (i+1) (by omega)
    omega
  exact (map_ne_zero_iff _ (RingHom.injective _)).mpr (coeff_unit _ _ _ _ t.prime
    t.large hb (t.positive _ (by omega)) (t.hol _ hi) (t.next _ hi))

theorem Tower.link (t : Tower p N l x z s E) {i : ℕ} (hi : i < l) :
    iterDer t.prime (E i) = hwt K p N s i • E (i+1) :=
  t.short t.prime t.odd t.large (E i) (E (i+1)) (t.basis i hi.le) (t.basis _ hi)
    (t.hol _ hi) (t.next i hi.le)

theorem Tower.end_zero (t : Tower p N l x z s E) :
    iterDer t.prime (E l) = 0 :=
  t.last t.prime t.odd t.large (E l) (t.basis l le_rfl) t.pole t.bound (t.next _ le_rfl)

theorem Tower.nil (t : Tower p N l x z s E) (i : ℕ) (hi : i ≤ l) (u : K) :
    (E i)^[p^(l+1-i)] u = 0 := by
  let : Fact p.Prime := ⟨t.prime⟩
  induction hi using Nat.decreasingInduction with
  | self =>
    rw [show l+1-l=1 by omega, pow_one,← iterDer_apply t.prime,t.end_zero]
    rfl
  | of_succ i hi ih =>
    rw [show l+1-i=l+1-(i+1)+1 by omega,pow_succ',
      multiple_power t.prime (E i) (E (i+1)) _ (prime_constant _ _) (t.link hi),ih,mul_zero]

theorem Tower.powers (t : Tower p N l x z s E) {i : ℕ} (hi : i < l) (u : K) :
    (E i)^[p^(l+1-i)-1] u =
      (E (i+1))^[p^(l+1-(i+1))-1] ((E i)^[p-1] u) := by
  let : Fact p.Prime := ⟨t.prime⟩
  let m := l+1-(i+1)
  have hp := t.prime.pos
  have ha : p^m ≥ 1 := Nat.one_le_pow _ _ hp
  have hb : p^(l+1-i)-1 = p*(p^m-1)+(p-1) := by
    rw [show l+1-i=m+1 by unfold m;omega,pow_succ',Nat.mul_sub,Nat.mul_one]
    have := Nat.le_mul_of_pos_right p ha
    omega
  have hc : hwt K p N s i ^ p = hwt K p N s i := by
    unfold hwt
    rw [← map_pow, ZMod.pow_card]
  have hd : hwt K p N s i ^ (p^m) = hwt K p N s i := by
    induction m with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_mul, ih, hc]
  have hu : hwt K p N s i ^ (p^m-1) = 1 := by
    apply mul_right_cancel₀ (t.unit hi.le)
    rw [← pow_succ, Nat.sub_add_cancel ha,hd,one_mul]
  unfold hwt at hu
  rw [hb, Function.iterate_add_apply,
    multiple_power t.prime (E i) (E (i+1)) _ (prime_constant _ _) (t.link hi), hu,one_mul]


theorem Tower.top (t : Tower p N l x z s E) (d : ℕ → K)
    (hd : ∀ i ≤ l, ∀ j, E i (d j) = 0) (v : K) (i : ℕ) (hi : i ≤ l) :
    (E i)^[p^(l+1-i)-1] (contraction N x z d v (E i)) =
      -d (s (l+1)) * ∏ j ∈ Ico i (l+1), hwt K p N s j := by
  let : Fact p.Prime := ⟨t.prime⟩
  induction hi using Nat.decreasingInduction with
  | self =>
    rw [show l+1-l=1 by omega,pow_one, t.contract_last t.prime t.odd t.large (E l)
      (t.basis l le_rfl) t.pole t.bound (t.next l le_rfl) d (hd l le_rfl) v]
    simp [hwt]
  | of_succ i hi ih =>
    have hc : E (i+1) (hwt K p N s i) = 0 := prime_constant _ _
    have hb : 0 < p^(l+1-(i+1))-1 := by
      have := Nat.one_lt_pow (show l+1-(i+1) ≠ 0 by omega) t.prime.one_lt
      omega
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    have he : (E (i+1))^[p^(l+1-(i+1))-1]
        (contraction N x z d v (E (i+1)) - d (s (i+1))) =
        (E (i+1))^[p^(l+1-(i+1))-1] (contraction N x z d v (E (i+1))) := by
      rw [hn,Function.iterate_succ_apply,Function.iterate_succ_apply (E (i+1) : K → K) n
        (contraction N x z d v (E (i+1))),map_sub,hd (i+1) hi, sub_zero]
    unfold hwt at hc
    rw [t.powers hi,t.contract_next t.prime t.odd t.large (E i) (E (i+1)) (t.basis i hi.le)
      (t.basis _ hi) (t.positive _ (by omega)) (t.hol _ hi) (t.next i hi.le) d (hd i hi.le) v,
      const_rule (E (i+1)) hc, he, ih,prod_eq_prod_Ico_succ_bot (show i < l+1 by omega)]
    unfold hwt
    ring

end MixedDerivatives
