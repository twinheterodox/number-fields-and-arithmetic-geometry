module

public import Adelic.Product
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace Adelic

inductive Kind
| gTwo
| eEight
deriving DecidableEq

instance : Fintype Kind := ⟨{.gTwo,.eEight},by intro k; cases k <;> simp⟩

structure Place where
  kind : Kind
  p : ℕ
  prime : p.Prime
deriving DecidableEq

def Kind.positiveRoots : Kind → ℕ
  | .gTwo => 6
  | .eEight => 120

/-- Half of each fundamental degree. -/
def Kind.halves : Kind → List ℕ
  | .gTwo => [1,3]
  | .eEight => [1,4,6,7,9,10,12,15]

def factors (p : ℕ) : List ℕ → ℕ
  | [] => 1
  | d :: ds => (p ^ (d+d) - 1) * factors p ds

def splitOrder (k : Kind) (p : ℕ) := p ^ k.positiveRoots * factors p k.halves

private theorem factor_bounds {p d : ℕ} (hp : 2 ≤ p) (hd : 0 < d) :
    p ^ (d+d-1) ≤ p ^ (d+d) - 1 ∧ 0 < p ^ (d+d) - 1 := by
  have h : 0 < p ^ (d+d-1) := Nat.pow_pos (by omega)
  have h' := Nat.mul_le_mul_left (p ^ (d+d-1)) hp
  rw [← Nat.pow_succ,show (d+d-1).succ = d+d by omega] at h'
  omega

private theorem factors_mono {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) (ds : List ℕ)
    (hd : ∀ d ∈ ds, 0 < d) : 0 < factors p ds ∧ factors p ds ≤ factors q ds := by
  induction ds with
  | nil => exact ⟨Nat.one_pos,le_rfl⟩
  | cons d ds ih =>
    have hi := ih (fun a ha => hd a (List.mem_cons_of_mem _ ha))
    exact ⟨Nat.mul_pos (factor_bounds hp (hd d (by simp))).2 hi.1,
      Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.pow_le_pow_left hpq _) _) hi.2⟩

theorem order_mono (k : Kind) {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q) :
    splitOrder k p < splitOrder k q := by
  have h := factors_mono hp hpq.le k.halves (by cases k <;> decide)
  exact Nat.mul_lt_mul_of_lt_of_le (Nat.pow_lt_pow_left hpq (by cases k <;> decide))
    h.2 (h.1.trans_le h.2)

private theorem lower {p : ℕ} (hp : 2 ≤ p) (ds : List ℕ) (hd : ∀ d ∈ ds, 0 < d) :
    p ^ (ds.map (fun d => d+d-1)).sum ≤ factors p ds := by
  induction ds with
  | nil => simp [factors]
  | cons d ds ih =>
    rw [List.map_cons,List.sum_cons,Nat.pow_add]
    exact Nat.mul_le_mul (factor_bounds hp (hd d (by simp))).1
      (ih (fun a ha => hd a (List.mem_cons_of_mem _ ha)))

theorem order_lower (k : Kind) {p : ℕ} (hp : 2 ≤ p) :
    p ^ (k.positiveRoots + k.positiveRoots) ≤ splitOrder k p := by
  have he : (k.halves.map (fun d => d+d-1)).sum = k.positiveRoots := by cases k <;> decide
  rw [Nat.pow_add,splitOrder]
  refine Nat.mul_le_mul_left _ ?_
  simpa only [he] using lower hp k.halves (by cases k <;> decide)

private theorem upper (p : ℕ) (ds : List ℕ) :
    factors p ds ≤ p ^ (ds.map (fun d => d+d)).sum := by
  induction ds with
  | nil => simp [factors]
  | cons d ds ih =>
    rw [List.map_cons,List.sum_cons,Nat.pow_add]
    exact Nat.mul_le_mul (Nat.sub_le _ _) ih

def Kind.rank : Kind → ℕ
  | .gTwo => 2
  | .eEight => 8

def Kind.half : Kind → ℕ
  | .gTwo => 3
  | .eEight => 29

def Kind.degree : Kind → ℕ
  | .gTwo => 7
  | .eEight => 248

def Kind.dim : Kind → ℕ
  | .gTwo => 14
  | .eEight => 248

theorem order_upper (k : Kind) (p : ℕ) : splitOrder k p ≤ p ^ k.dim := by
  have he : k.dim = k.positiveRoots + (k.halves.map (fun d => d+d)).sum := by
    cases k <;> decide
  rw [he,Nat.pow_add]
  exact Nat.mul_le_mul_left _ (upper p k.halves)

private theorem small_divisor {p q : ℕ} (hp : 2 ≤ p) (hq : Nat.Prime q)
    (ds : List ℕ) (hd : ∀ d ∈ ds, 0 < d ∧ d ≤ 15) (h : q ∣ factors p ds) :
    q ≤ p ^ 15 + 1 := by
  induction ds with
  | nil => exact (hq.not_dvd_one h).elim
  | cons d ds ih =>
    rw [factors,hq.dvd_mul] at h
    rcases h with h|h
    · obtain ⟨hd₁,hd₂⟩ := hd d (by simp)
      have hpow := Nat.pow_le_pow_right (show 0 < p by omega) hd₂
      have hpos := Nat.pow_le_pow_right (show 0 < p by omega) (show 1 ≤ d from hd₁)
      rw [pow_one] at hpos
      have he : p ^ (d+d) - 1 = (p ^ d - 1) * (p ^ d + 1) := by
        rw [Nat.pow_add,Nat.sub_mul,one_mul,Nat.mul_add,mul_one]
        omega
      rw [he,hq.dvd_mul] at h
      rcases h with h|h
      · exact (Nat.le_of_dvd (by omega) h).trans (by omega)
      · exact (Nat.le_of_dvd (by omega) h).trans (by omega)
    · exact ih (fun a ha => hd a (List.mem_cons_of_mem _ ha)) h

/-- The two order formulas never agree, even at different primes.
A prime divisor of the E₈ order is at most p^15+1. At that scale the
entire G₂ order is still too small. -/
theorem different_orders {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) :
    splitOrder .gTwo q ≠ splitOrder .eEight p := by
  intro he
  have hd : q ∣ splitOrder .eEight p := by
    rw [← he,splitOrder]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
  have h₁ : q ≤ p ^ 16 := by
    have h₂ := hp.two_le
    have h₃ := Nat.pow_pos (n := 15) hp.pos
    have h₄ := Nat.mul_le_mul_left (p ^ 15) h₂
    rw [← Nat.pow_succ] at h₄
    change p ^ 15 * 2 ≤ p ^ 16 at h₄
    rcases (hq.dvd_mul.mp hd) with h|h
    · exact (Nat.le_of_dvd hp.pos (hq.dvd_of_dvd_pow h)).trans
        (by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (show 1 ≤ 16 by decide))
    · have := small_divisor hp.two_le hq Kind.eEight.halves (by decide) h
      omega
  have ht : p ^ (16*14) < p ^ (120+120) :=
    Nat.pow_lt_pow_right hp.one_lt (by decide)
  rw [Nat.pow_mul] at ht
  exact (not_le_of_gt ht) ((order_lower .eEight hp.two_le).trans
    (he ▸ (order_upper .gTwo q).trans (Nat.pow_le_pow_left h₁ 14)))

theorem place_injective (a b : Place)
    (h : splitOrder a.kind a.p = splitOrder b.kind b.p) : a = b := by
  rcases a with ⟨i,p,hp⟩
  rcases b with ⟨j,q,hq⟩
  change splitOrder i p = splitOrder j q at h
  have hij : i = j := by
    cases i <;> cases j
    · rfl
    · exact (different_orders hq hp h).elim
    · exact (different_orders hp hq h.symm).elim
    · rfl
  subst j
  rcases lt_trichotomy p q with h'|h'|h'
  · exact ((order_mono i hp.two_le h').ne h).elim
  · subst q; rfl
  · exact ((order_mono i hq.two_le h').ne h.symm).elim

theorem place_of_kernel {Γ S T : Type} [Group Γ] [Group S] [Group T]
    [Nontrivial S] [IsSimpleGroup T] {a b : Place}
    (p : Γ →* S) (q : Γ →* T) (hp : Function.Surjective p) (hq : Function.Surjective q)
    (ha : Nat.card S = splitOrder a.kind a.p) (hb : Nat.card T = splitOrder b.kind b.p)
    (h : p.ker = q.ker) : a = b := by
  obtain ⟨e,_⟩ := graph_of_le p q hp hq h.ge
  exact place_injective a b (ha.symm.trans ((Nat.card_congr e.symm.toEquiv).trans hb))

end Adelic
