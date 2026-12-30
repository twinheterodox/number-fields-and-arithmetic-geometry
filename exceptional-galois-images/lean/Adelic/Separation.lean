module

public import Adelic.Parameters

@[expose] public section
namespace Adelic

/-- Heights use binary length as a slowly growing square-divisor threshold. -/
def bits (N : ℕ) := Nat.log 2 N + 1

def cap (S N : ℕ) := S*(bits N*bits N*bits N)^3

def budget (S N : ℕ) := cap S (scale N) ^ 2

theorem bits_mono : Monotone bits := fun _ _ h => Nat.add_le_add_right (Nat.log_mono_right h) _

theorem cap_mono (S : ℕ) : Monotone (cap S) := by
  intro u v h
  have hb := bits_mono h
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul hb hb) hb) _)

theorem budget_mono (S : ℕ) : Monotone (budget S) := fun _ _ h =>
  Nat.pow_le_pow_left (cap_mono S (scale_mono h)) _

def Large (S N : ℕ) : Prop := cap S N ^ 2 ≤ N ∧ budget S N ^ 2 ≤ N-1

def Kept (S : ℕ) (x : ℚ) : Prop :=
  Valid x ∧ Large S (ht x) ∧ ∀ i, Short (bits (ht x)) (size x i)

variable {S ℓ N : ℕ} {x y : ℚ}

theorem Kept.cover (hS : 0 < S) (h : Kept S x) :
    ∃ c ≤ cap S (ht x), Covers S x c ∧ c^2 ≤ ht x ∧ c ≤ ht x := by
  obtain ⟨c,hc,hc'⟩ := short_cover hS h.1 h.2.2
  have hs := (Nat.pow_le_pow_left hc 2).trans h.2.1.1
  exact ⟨c,hc,hc',hs,(Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hs⟩

theorem partner {n : ℕ} (hS : 0 < S) (hn : 1 < n) (hy' : ht y ≤ N)
    (hl : ℓ.Prime) (h : Matches S ℓ (n : ℚ) y) (hx : Kept S (n : ℚ)) (hy : Kept S y) :
    n ≤ scale N := by
  obtain ⟨c,_,hc,hc',_⟩ := hx.cover hS
  obtain ⟨d,_,hd,_,hd'⟩ := hy.cover hS
  rw [ht_nat hn.le] at hc'
  exact partner_bound hn hy.1 hy' hl h hc hd hc' (hd'.trans hy')

theorem common_budget (hS : 0 < S) (hx : Kept S x) (hy : Kept S y)
    (hx' : ht x ≤ scale N) (hy' : ht y ≤ N) (h : Matches S ℓ x y) :
    ∃ c, 0 < c ∧ c ≤ budget S N ∧ ∀ i,
      Excess ℓ c (size x i) (size y i) ∧ Excess ℓ c (size y i) (size x i) := by
  obtain ⟨a,ha,ha',_⟩ := hx.cover hS
  obtain ⟨b,hb,hb',_⟩ := hy.cover hS
  refine ⟨a*b,Nat.mul_pos ha'.1 hb'.1,?_,fun i => ⟨h.excess hx.1 hy.1 ha' hb' i,?_⟩⟩
  · rw [budget,sq]
    exact Nat.mul_le_mul (ha.trans (cap_mono S hx'))
      (hb.trans (cap_mono S (hy'.trans (le_scale _))))
  · rw [mul_comm]; exact h.symm.excess hy.1 hx.1 hb' ha' i

private theorem no_larger {m n : ℕ} (hS : 0 < S) (hm : 1 < m) (hmn : m < n)
    (hl : ℓ.Prime) (h : Matches S ℓ (m : ℚ) (n : ℚ))
    (hx : Kept S (m : ℚ)) (hy : Kept S (n : ℚ)) : False := by
  have hn := hm.trans hmn
  have ht := partner hS hn (N := m) (ht_nat hm.le).le hl h.symm hy hx
  obtain ⟨c,hc,hc',he⟩ := common_budget hS hy hx
    ((ht_nat hn.le).le.trans ht) (ht_nat hm.le).le h.symm
  obtain ⟨h₀,h₀'⟩ := he .zero
  obtain ⟨h₁,h₁'⟩ := he .one
  rw [size_nat_zero,size_nat_zero] at h₀ h₀'
  rw [size_nat_one hn.le,size_nat_one hm.le] at h₁ h₁'
  have hbound := hx.2.1.2
  rw [ht_nat hm.le] at hbound
  apply cross_impossible hm hmn hl (Nat.mul_pos hc hc)
    ((Nat.mul_le_mul hc' hc').trans (by rw [← sq]; exact hbound))
  · exact h₀'.mul h₁ (by omega) (by omega) (by omega) (by omega) hc hc
  · exact h₀.mul h₁' (by omega) (by omega) (by omega) (by omega) hc hc

theorem integer_separation {m n : ℕ} (hS : 0 < S) (hm : 1 < m) (hn : 1 < n)
    (hl : ℓ.Prime) (h : Matches S ℓ (m : ℚ) (n : ℚ))
    (hx : Kept S (m : ℚ)) (hy : Kept S (n : ℚ)) : m = n := by
  rcases lt_trichotomy m n with hmn|hmn|hmn
  · exact (no_larger hS hm hmn hl h hx hy).elim
  · exact hmn
  · exact (no_larger hS hn hmn hl h.symm hy hx).elim

/-- Integers have priority even over rational partners of smaller height.
For nonintegers remove both endpoints of any tie. -/
def Earlier (x y : ℚ) : Prop := (∃ n : ℕ, 1 < n ∧ x = n) ∨ ht x ≤ ht y

def Collision (S : ℕ) (y : ℚ) : Prop :=
  ∃ x : ℚ, x ≠ y ∧ Kept S x ∧ Earlier x y ∧ ∃ ℓ : ℕ, ℓ.Prime ∧ Matches S ℓ x y

def Extension (S : ℕ) (Q : Set ℚ) : Set ℚ :=
  {x | x ∈ Q ∧ Kept S x ∧ ((∃ n : ℕ, 1 < n ∧ x = n) ∨
    (budget S (ht x) < x.den ∧ 1 < x.den ∧ ¬Collision S x))}

theorem extension_separation {Q : Set ℚ} (hS : 0 < S) (hl : ℓ.Prime)
    (hx : x ∈ Extension S Q) (hy : y ∈ Extension S Q) (h : Matches S ℓ x y) : x = y := by
  by_contra hne
  have hx' := hx.2.1
  have hy' := hy.2.1
  rcases hx.2.2 with ⟨m,hm,rfl⟩|hx''
  · rcases hy.2.2 with ⟨n,hn,rfl⟩|hy''
    · exact hne (congrArg _ (integer_separation hS hm hn hl h hx' hy'))
    · exact hy''.2.2 ⟨_,hne,hx',Or.inl ⟨m,hm,rfl⟩,ℓ,hl,h⟩
  · rcases hy.2.2 with ⟨n,hn,rfl⟩|hy''
    · exact hx''.2.2 ⟨_,Ne.symm hne,hy',Or.inl ⟨n,hn,rfl⟩,ℓ,hl,h.symm⟩
    · rcases le_total (ht x) (ht y) with he|he
      · exact hy''.2.2 ⟨_,hne,hx',Or.inr he,ℓ,hl,h⟩
      · exact hx''.2.2 ⟨_,Ne.symm hne,hy',Or.inr he,ℓ,hl,h.symm⟩

theorem extension_integers (S : ℕ) (Q : Set ℚ) (z : ℤ) :
    (z : ℚ) ∈ Extension S Q ↔ ∃ n : ℕ, z = n ∧ 1 < n ∧ (n : ℚ) ∈ Q ∧ Kept S (n : ℚ) := by
  constructor
  · rintro ⟨hq,hk,⟨n,hn,he⟩|⟨_,hd,_⟩⟩
    · exact ⟨n,by exact_mod_cast he,hn,he ▸ hq,he ▸ hk⟩
    · simp at hd
  · rintro ⟨n,rfl,hn,hq,hk⟩
    rw [Int.cast_natCast]
    exact ⟨hq,hk,Or.inl ⟨n,hn,rfl⟩⟩

end Adelic
