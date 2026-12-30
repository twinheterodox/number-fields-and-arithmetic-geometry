module

public import Adelic.Separation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace Adelic

def solve (u : Branch → ℚ) : ℚ := (u .infty - u .one) / (u .zero - u .one)

/-- The three signed ratios determine the second point. -/
theorem recover {x y : ℚ} (hne : x ≠ y) (u : Branch → ℚ)
    (he : ∀ i, (entry x i : ℚ) = u i * (entry y i : ℚ)) : y = solve u := by
  have h₀ := he .zero
  have h₁ := he .infty
  have h₂ := he .one
  simp only [entry,Int.cast_natCast,Int.cast_sub] at h₀ h₁ h₂
  have hd : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_pos.ne'
  have hd' : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_pos.ne'
  have h : (y.num : ℚ)*(u .zero-u .one) = (u .infty-u .one)*y.den := by
    linear_combination h₂ - h₀ + h₁
  have hu : u .zero - u .one ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at h
    have hi := (mul_eq_zero.mp h.symm).resolve_right hd
    have hu' : u .zero = u .infty := (sub_eq_zero.mp hz).trans (sub_eq_zero.mp hi).symm
    apply hne
    rw [← x.num_div_den,← y.num_div_den,div_eq_div_iff hd' hd,h₀,h₁,hu']
    ring
  rw [solve,← y.num_div_den,div_eq_div_iff hd hu]
  exact h

def RatioWord (B E : ℕ) := Bool × (Fin (B+1) × Fin E) × (Fin (B+1) × Fin E)

instance (B E : ℕ) : Fintype (RatioWord B E) :=
  inferInstanceAs (Fintype (Bool × (Fin (B+1) × Fin E) × (Fin (B+1) × Fin E)))

def readRatio {B E : ℕ} (l : ℕ) (w : RatioWord B E) : ℚ :=
  let num := w.2.1.1.val * l ^ w.2.1.2.val
  let den := w.2.2.1.val * l ^ w.2.2.2.val
  if w.1 then (num : ℚ) / den else -((num : ℚ) / den)

def lengthBound (N : ℕ) := bits (2*scale N)

abbrev Record (S N : ℕ) :=
  Fin (2*N+1) × (Branch → RatioWord (budget S N) (lengthBound N))

def decode {S N : ℕ} (w : Record S N) : ℚ := solve fun i => readRatio w.1.val (w.2 i)

variable {N ℓ S c : ℕ} {x y : ℚ}

private theorem signed {a b : ℤ} (ha : 0 < a.natAbs) (hb : 0 < b.natAbs) :
    ∃ z : Bool, (a : ℚ) = (if z then (cut a.natAbs b.natAbs : ℚ) / cut b.natAbs a.natAbs
      else -((cut a.natAbs b.natAbs : ℚ) / cut b.natAbs a.natAbs)) * b := by
  have hd : (cut b.natAbs a.natAbs : ℚ) ≠ 0 := by
    exact_mod_cast (cut_pos hb a.natAbs).ne'
  have he : (a.natAbs : ℚ) = (cut a.natAbs b.natAbs : ℚ) / cut b.natAbs a.natAbs * b.natAbs := by
    rw [div_mul_eq_mul_div,eq_div_iff hd,mul_comm]
    exact_mod_cast (cut_cross b.natAbs a.natAbs)
  have sa : (a : ℚ) = a.natAbs ∨ (a : ℚ) = -(a.natAbs : ℚ) := by
    rw [← Int.cast_natCast (R := ℚ) a.natAbs,← Int.cast_neg]
    exact_mod_cast (show a = (a.natAbs : ℤ) ∨ a = -(a.natAbs : ℤ) by omega)
  have sb : (b : ℚ) = b.natAbs ∨ (b : ℚ) = -(b.natAbs : ℚ) := by
    rw [← Int.cast_natCast (R := ℚ) b.natAbs,← Int.cast_neg]
    exact_mod_cast (show b = (b.natAbs : ℤ) ∨ b = -(b.natAbs : ℤ) by omega)
  rcases sa with h|h <;> rcases sb with h'|h'
  · exact ⟨true,by rw [h,h']; exact he⟩
  · exact ⟨false,by rw [h,h']; simpa only [Bool.false_eq_true,ite_false,neg_mul_neg] using he⟩
  · exact ⟨false,by rw [h,h',he]; simp⟩
  · exact ⟨true,by rw [h,h',he]; simp⟩

private theorem half_word {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ 2*scale N)
    (hl : ℓ.Prime) (hc : 0 < c) (hc' : c ≤ budget S N) (h : Excess ℓ c a b)
    (hs : ℓ ∣ a → ℓ ≤ 2*N) :
    ∃ t : Fin (budget S N + 1) × Fin (lengthBound N),
      cut a b = t.1.val * (min ℓ (2*N)) ^ t.2.val := by
  obtain ⟨u,e,_,hu,he,hd,hue⟩ := h.code ha hb hc hl
  have he' : e < lengthBound N := Nat.lt_succ_of_le (he.trans (Nat.log_mono_right ha'))
  refine ⟨(⟨u,Nat.lt_succ_of_le (hu.trans hc')⟩,⟨e,he'⟩),?_⟩
  change cut a b = u * min ℓ (2*N) ^ e
  by_cases hz : e = 0
  · simpa [hz] using hue
  rw [min_eq_left (hs (hd hz)),hue]

private theorem words (hx : Kept S x) (hy : Kept S y) (hx' : ht x ≤ scale N)
    (hy' : ht y ≤ N) (hl : ℓ.Prime) (hc : 0 < c) (hc' : c ≤ budget S N)
    (he : ∀ i, Excess ℓ c (size x i) (size y i) ∧ Excess ℓ c (size y i) (size x i))
    (hs : ∀ i, ℓ ∣ size x i → ℓ ≤ 2*N) (i : Branch) :
    ∃ w : RatioWord (budget S N) (lengthBound N),
      (entry x i : ℚ) = readRatio (min ℓ (2*N)) w * (entry y i : ℚ) := by
  have hb := (size_le y i).trans (Nat.mul_le_mul_left 2 hy')
  obtain ⟨a,ha⟩ := half_word (hx.1 i) (hy.1 i)
    ((size_le x i).trans (Nat.mul_le_mul_left 2 hx')) hl hc hc' (he i).1 (hs i)
  obtain ⟨b,hd⟩ := half_word (hy.1 i) (hx.1 i)
    (hb.trans (Nat.mul_le_mul_left 2 (le_scale N))) hl hc hc' (he i).2
    (fun h => (Nat.le_of_dvd (hy.1 i) h).trans hb)
  obtain ⟨z,hz⟩ := signed (a := entry x i) (b := entry y i) (hx.1 i) (hy.1 i)
  refine ⟨(z,a,b),?_⟩
  unfold size at ha hd
  rw [ha,hd] at hz
  exact hz

/-- Even for an integer partner above the box, an active missing prime
is at most 2N unless the second point has small denominator. -/
theorem encode_collision (hS : 0 < S) (hy : Kept S y) (hy' : ht y ≤ N)
    (hden : budget S (ht y) < y.den) (h : Collision S y) :
    ∃ w : Record S N, y = decode w := by
  obtain ⟨x,hne,hx,hxy,ℓ,hl,hm⟩ := h
  have hb : ht x ≤ scale (ht y) := by
    rcases hxy with ⟨n,hn,rfl⟩|he
    · rw [ht_nat hn.le]
      exact partner hS hn le_rfl hl hm hx hy
    · exact he.trans (le_scale _)
  obtain ⟨c,hc,hc',he⟩ := common_budget hS hx hy hb le_rfl hm
  have hs (i : Branch) (h : ℓ ∣ size x i) : ℓ ≤ 2*N := by
    rcases hxy with ⟨n,hn,rfl⟩|hle
    · by_contra hgt
      have hd : ¬ℓ ∣ size y .infty :=
        fun hd => hgt ((Nat.le_of_dvd (hy.1 .infty) hd).trans
          ((size_le y _).trans (Nat.mul_le_mul_left _ hy')))
      have hu := (he .infty).2.bound (hy.1 .infty) (hx.1 .infty) hc hd
      simp [size,entry] at hu
      exact (not_le_of_gt hden) (hu.trans hc')
    · exact (Nat.le_of_dvd (hx.1 i) h).trans
        ((size_le x i).trans (Nat.mul_le_mul_left _ (hle.trans hy')))
  have hw := words hx hy (hb.trans (scale_mono hy')) hy' hl hc
    (hc'.trans (budget_mono S hy')) he hs
  choose w hw' using hw
  exact ⟨(⟨min ℓ (2*N),Nat.lt_succ_of_le (min_le_right _ _)⟩,w),recover hne _ hw'⟩

end Adelic
