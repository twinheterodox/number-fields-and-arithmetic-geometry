module

public import Adelic.Ratio
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace Adelic

inductive Branch
| zero
| infty
| one
deriving DecidableEq

instance : Fintype Branch := ⟨{.zero,.infty,.one},by intro i; cases i <;> simp⟩

def ht (x : ℚ) : ℕ := max x.num.natAbs x.den

def entry (x : ℚ) : Branch → ℤ
  | .zero => x.num
  | .infty => x.den
  | .one => x.num - x.den

def size (x : ℚ) (i : Branch) : ℕ := (entry x i).natAbs

def Valid (x : ℚ) : Prop := ∀ i, 0 < size x i

theorem valid_iff (x : ℚ) : Valid x ↔ x ≠ 0 ∧ x ≠ 1 := by
  have hden := x.den_pos
  constructor
  · intro h
    constructor
    · rintro rfl; simpa [size,entry] using h .zero
    · rintro rfl; simpa [size,entry] using h .one
  · rintro ⟨h₀,h₁⟩ i
    have hn := Rat.num_ne_zero.mpr h₀
    have hne : x.num ≠ x.den := by
      intro he
      apply h₁
      have h := x.num_div_den
      rw [he,Int.cast_natCast,div_self (by exact_mod_cast hden.ne')] at h
      exact h.symm
    cases i <;> simp only [size,entry] <;> omega

theorem ht_pos (x : ℚ) : 0 < ht x := x.den_pos.trans_le (le_max_right _ _)

theorem size_le (x : ℚ) (i : Branch) : size x i ≤ 2 * ht x := by
  have := Int.natAbs_sub_le x.num x.den
  cases i <;> simp only [size,entry,ht] <;> omega

theorem ht_nat {n : ℕ} (hn : 1 ≤ n) : ht (n : ℚ) = n := by
  simp [ht,max_eq_left hn]

theorem size_nat_zero (n : ℕ) : size (n : ℚ) .zero = n := by simp [size,entry]

theorem size_nat_one {n : ℕ} (hn : 1 ≤ n) : size (n : ℚ) .one = n-1 := by
  simp only [size,entry,Rat.num_natCast,Rat.den_natCast]
  omega

theorem valid_nat {n : ℕ} (hn : 1 < n) : Valid (n : ℚ) := by
  rw [valid_iff]
  exact ⟨by exact_mod_cast (show n ≠ 0 by omega),by exact_mod_cast hn.ne'⟩

/-- S is a positive integer divisible by every excluded prime. -/
def Ordinary (S : ℕ) (x : ℚ) (p : ℕ) : Prop :=
  ¬p ∣ S ∧ ∀ i, (size x i).factorization p ≤ 1

def Matches (S ℓ : ℕ) (x y : ℚ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ ℓ → Ordinary S x p → Ordinary S y p →
    ∀ i, p ∣ size x i ↔ p ∣ size y i

/-- A single positive integer absorbs the exceptional prime powers. -/
def Covers (S : ℕ) (x : ℚ) (c : ℕ) : Prop :=
  0 < c ∧ ∀ p : ℕ, p.Prime → Ordinary S x p ∨
    (0 < c.factorization p ∧ ∀ i, (size x i).factorization p ≤ c.factorization p)

variable {S ℓ c d : ℕ} {x y : ℚ}

theorem Matches.symm (h : Matches S ℓ x y) : Matches S ℓ y x :=
  fun p hp hn hy hx i => (h p hp hn hx hy i).symm

theorem Matches.excess (h : Matches S ℓ x y) (hx : Valid x) (hy : Valid y)
    (hc : Covers S x c) (hd : Covers S y d) (i : Branch) :
    Excess ℓ (c*d) (size x i) (size y i) := by
  intro p hp hn
  rw [Nat.factorization_mul hc.1.ne' hd.1.ne',Finsupp.add_apply]
  rcases hc.2 p hp with h₁|h₁
  · have hx' := h₁.2 i
    rcases hd.2 p hp with h₂|h₂
    · have he := h p hp hn h₁ h₂ i
      rw [hp.dvd_iff_one_le_factorization (hx i).ne',
        hp.dvd_iff_one_le_factorization (hy i).ne'] at he
      omega
    · have := h₂.1
      omega
  · have := h₁.2 i
    omega

def Short (t n : ℕ) : Prop := ∀ j : ℕ, j^2 ∣ n → j ≤ t

theorem Short.extract {t n : ℕ} (hn : 0 < n) (h : Short t n) :
    ∃ j, 0 < j ∧ j ≤ t ∧ ∀ p, n.factorization p ≤ 2*j.factorization p + 1 := by
  obtain ⟨b,a,hb,ha⟩ := exists_sq_mul_squarefree n
  have hb' : 0 < b := Nat.pos_of_ne_zero (by intro he; simp [he] at hb; omega)
  have ha' : a ≠ 0 := by intro he; simp [he] at hb; omega
  refine ⟨b,hb',h b ⟨a,hb.symm⟩,?_⟩
  intro p
  rw [← hb,Nat.factorization_mul (pow_ne_zero _ hb'.ne') ha',Finsupp.add_apply,
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  exact Nat.add_le_add_left ((Nat.squarefree_iff_factorization_le_one ha').mp ha p) _

theorem short_cover {t : ℕ} (hS : 0 < S) (hx : Valid x)
    (ht : ∀ i, Short t (size x i)) : ∃ c ≤ S*(t*t*t)^3, Covers S x c := by
  obtain ⟨a,ha,ha',ha''⟩ := (ht .zero).extract (hx .zero)
  obtain ⟨b,hb,hb',hb''⟩ := (ht .infty).extract (hx .infty)
  obtain ⟨e,he,he',he''⟩ := (ht .one).extract (hx .one)
  have hab := Nat.mul_pos ha hb
  have habe := Nat.mul_pos hab he
  refine ⟨S*(a*b*e)^3,Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul ha' hb') he') _),
    Nat.mul_pos hS (Nat.pow_pos habe),?_⟩
  intro p hp
  rw [Nat.factorization_mul hS.ne' (pow_ne_zero _ habe.ne'),Finsupp.add_apply,
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
    Nat.factorization_mul hab.ne' he.ne',Nat.factorization_mul ha.ne' hb.ne',
    Finsupp.add_apply,Finsupp.add_apply]
  have h₀ := ha'' p
  have h₁ := hb'' p
  have h₂ := he'' p
  by_cases hz : S.factorization p + 3*(a.factorization p+b.factorization p+e.factorization p) = 0
  · left
    refine ⟨fun h => ?_,fun i => ?_⟩
    · have := hp.factorization_pos_of_dvd hS.ne' h
      omega
    · cases i <;> omega
  · right
    refine ⟨by omega,fun i => ?_⟩
    cases i <;> omega

/-- Scale used when the integer partner could be larger than the rational. -/
def scale (N : ℕ) := (4*N*N)^2

theorem scale_mono : Monotone scale := fun _ _ h =>
  Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h) _

theorem le_scale (N : ℕ) : N ≤ scale N := by
  unfold scale
  by_cases h : N = 0
  · simp [h]
  · have hn : 0 < N := Nat.pos_of_ne_zero h
    exact le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide : 0 < 4) hn))
      (Nat.le_self_pow (by decide) _)

theorem partner_bound {n N : ℕ} (hn : 1 < n) (hy : Valid y) (hy' : ht y ≤ N)
    (hl : ℓ.Prime) (h : Matches S ℓ (n : ℚ) y)
    (hc : Covers S (n : ℚ) c) (hd : Covers S y d)
    (hc' : c^2 ≤ n) (hd' : d ≤ N) : n ≤ scale N := by
  have hex : ∃ i, n-1 ≤ size (n : ℚ) i ∧ ¬ℓ ∣ size (n : ℚ) i := by
    by_cases hv : ℓ ∣ n
    · refine ⟨.one,by rw [size_nat_one hn.le],?_⟩
      rw [size_nat_one hn.le]
      intro hw
      exact hl.not_dvd_one (by simpa [show n-(n-1) = 1 by omega] using Nat.dvd_sub hv hw)
    · exact ⟨.zero,by rw [size_nat_zero]; omega,by rw [size_nat_zero]; exact hv⟩
  obtain ⟨i,hi,hi'⟩ := hex
  have hu := (h.excess (valid_nat hn) hy hc hd i).bound (valid_nat hn i) (hy i)
    (Nat.mul_pos hc.1 hd.1) hi'
  have hb : n-1 ≤ c*N*(2*N) :=
    hi.trans (hu.trans (Nat.mul_le_mul (Nat.mul_le_mul_left c hd')
      ((size_le y i).trans (Nat.mul_le_mul_left _ hy'))))
  have h₁ : n ≤ c*(4*N*N) := by
    rw [show c*(4*N*N) = 2*(c*N*(2*N)) by ring]
    omega
  have h₂ := Nat.pow_le_pow_left h₁ 2
  rw [mul_pow] at h₂
  have h₃ := h₂.trans (Nat.mul_le_mul_right _ hc')
  rw [sq] at h₃
  exact Nat.le_of_mul_le_mul_left h₃ (by omega)

end Adelic
