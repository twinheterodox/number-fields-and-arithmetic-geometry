module

public import Adelic.Squares
public import Mathlib.Data.Set.Card

@[expose] public section
noncomputable section
namespace Adelic
open Finset Filter

variable {α : Type}

/-- Coverage by a finite exceptional set of controlled size. -/
def Rare (k : ℕ) (A : ℕ → Set α) : Prop :=
  ∃ C : ℕ, ∀ᶠ N in atTop, ∃ s : Finset α, A N ⊆ ↑s ∧ s.card * bits N ≤ C * N^k

def Estimate (k : ℕ) (A : ℕ → Set α) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, (A N).Finite ∧
    ((A N).ncard : ℝ) ≤ C * (N : ℝ)^k / Real.log N

namespace Rare
variable {A B : ℕ → Set α} {k : ℕ}

theorem estimate (h : Rare k A) : Estimate k A := by
  obtain ⟨C,hC⟩ := h
  refine ⟨(C+1 : ℕ),by positivity,?_⟩
  filter_upwards [hC,eventually_gt_atTop 1] with N hN h₁
  obtain ⟨s,hs,hb⟩ := hN
  have hf := s.finite_toSet
  refine ⟨hf.subset hs,?_⟩
  have hl := Set.ncard_le_ncard hs hf
  rw [Set.ncard_coe_finset] at hl
  have ht := ((Nat.mul_le_mul_right (bits N) hl).trans hb).trans
    (Nat.mul_le_mul_right _ (Nat.le_succ _))
  apply (le_div_iff₀ (Real.log_pos (by exact_mod_cast h₁ : (1:ℝ) < N))).mpr
  refine (mul_le_mul_of_nonneg_left (log_bound (by omega : 0 < N))
    (by positivity : (0:ℝ) ≤ (A N).ncard)).trans ?_
  exact_mod_cast ht

theorem mono (h : Rare k A) (he : ∀ᶠ N in atTop, B N ⊆ A N) : Rare k B := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,?_⟩
  filter_upwards [hC,he] with N hN h'
  obtain ⟨s,hs,hb⟩ := hN
  exact ⟨s,h'.trans hs,hb⟩

theorem union (h : Rare k A) (h' : Rare k B) : Rare k (fun N => A N ∪ B N) := by
  classical
  obtain ⟨C,hC⟩ := h
  obtain ⟨D,hD⟩ := h'
  refine ⟨C+D,?_⟩
  filter_upwards [hC,hD] with N ha hb
  obtain ⟨s,hs,hs'⟩ := ha
  obtain ⟨t,ht,ht'⟩ := hb
  refine ⟨s ∪ t,by rw [coe_union]; exact Set.union_subset_union hs ht,?_⟩
  refine (Nat.mul_le_mul_right _ (card_union_le _ _)).trans ?_
  rw [add_mul,add_mul]
  exact Nat.add_le_add hs' ht'

theorem image {β : Type} (h : Rare k A) (f : α → β) :
    Rare k (fun N => f '' (A N)) := by
  classical
  obtain ⟨C,hC⟩ := h
  refine ⟨C,?_⟩
  filter_upwards [hC] with N ha
  obtain ⟨s,hs,hs'⟩ := ha
  exact ⟨s.image f,by rw [coe_image]; exact Set.image_mono hs,
    (Nat.mul_le_mul_right _ card_image_le).trans hs'⟩

end Rare

def intMiss (Q : Set ℚ) (N : ℕ) : Set ℕ := {n | 1 < n ∧ n ≤ N ∧ (n : ℚ) ∉ Q}

def ratMiss (Q : Set ℚ) (N : ℕ) : Set ℚ := {x | Valid x ∧ ht x ≤ N ∧ x ∉ Q}

def integerPart (Q : Set ℚ) : Set ℕ := {n | 1 < n ∧ (n : ℚ) ∈ Q}

def natMiss (X : Set ℕ) (N : ℕ) : Set ℕ := {n | 0 < n ∧ n ≤ N ∧ n ∉ X}

theorem bad_rare : Rare 1 (fun N => (badValues N : Set ℕ)) := by
  refine ⟨9,?_⟩
  filter_upwards [bad_card] with N h
  exact ⟨_,Set.Subset.rfl,by simpa using h⟩

theorem integer_count {Q : Set ℚ} (S : ℕ) (h : Rare 1 (intMiss Q)) :
    Rare 1 (natMiss (integerPart (Extension S Q))) := by
  have h₁ : Rare 1 (fun _ => ({1} : Set ℕ)) := by
    refine ⟨1,?_⟩
    filter_upwards [bits_power 1] with N hh
    exact ⟨{1},by simp,by simpa using hh⟩
  apply (((h.union h₁).union bad_rare).union (bad_rare.image Nat.succ)).mono
  filter_upwards [bad_controls S] with N hb
  rintro n ⟨hn,hn',hex⟩
  by_cases he : n = 1
  · exact Or.inl (Or.inl (Or.inr he))
  have hv : 1 < n := by omega
  by_cases hq : (n : ℚ) ∈ Q
  · by_cases h₀ : n ∈ badValues N
    · exact Or.inl (Or.inr h₀)
    by_cases h₂ : n-1 ∈ badValues N
    · exact Or.inr ⟨n-1,h₂,by omega⟩
    exfalso
    apply hex
    refine ⟨hv,hq,hb _ ((ht_nat hn).le.trans hn') (valid_nat hv)
      (by rw [size_nat_zero]; exact h₀) ?_,Or.inl ⟨n,hv,rfl⟩⟩
    intro i
    cases i with
    | zero => left; rw [size_nat_zero]; exact h₀
    | one => left; rw [size_nat_one hn]; exact h₂
    | infty =>
      right
      simp only [size,entry,Rat.den_natCast,Int.natAbs_natCast]
      intro j hj
      exact (Nat.le_self_pow (by decide : 2 ≠ 0) j).trans
        ((Nat.le_of_dvd Nat.one_pos hj).trans (bits_pos _))
  exact Or.inl (Or.inl (Or.inl ⟨hv,hn',hq⟩))

def withSign (s : Bool) (m : ℕ) : ℤ := if s then (m : ℤ) else -(m : ℤ)

theorem sign_exists (a : ℤ) : ∃ s, withSign s a.natAbs = a := by
  by_cases h : 0 ≤ a
  · exact ⟨true,by simp [withSign,abs_of_nonneg h]⟩
  · exact ⟨false,by simp [withSign,abs_of_neg (lt_of_not_ge h)]⟩

/-- Recover a rational from an absolute entry and a second coordinate. -/
def rebuild (k : Branch × Bool × Bool) (m n : ℕ) : ℚ :=
  match k.1 with
  | .zero => (withSign k.2.1 m : ℚ) / n
  | .infty => (withSign k.2.2 n : ℚ) / m
  | .one => ((withSign k.2.1 m + n : ℤ) : ℚ) / n

theorem rebuild_entry (x : ℚ) (i : Branch) :
    ∃ k n, n ≤ ht x ∧ rebuild k (size x i) n = x := by
  obtain ⟨a,ha⟩ := sign_exists x.num
  obtain ⟨b,hb⟩ := sign_exists (x.num - x.den)
  cases i with
  | zero =>
    refine ⟨(.zero,a,false),x.den,le_max_right _ _,?_⟩
    simp only [size,entry,rebuild,ha,Rat.num_div_den]
  | infty =>
    refine ⟨(.infty,false,a),x.num.natAbs,le_max_left _ _,?_⟩
    simp only [size,entry,rebuild,Int.natAbs_natCast,ha,Rat.num_div_den]
  | one =>
    refine ⟨(.one,b,false),x.den,le_max_right _ _,?_⟩
    simp only [size,entry,rebuild,hb,sub_add_cancel,Rat.num_div_den]

def fromValues (V : ℕ → Finset ℕ) (N : ℕ) : Set ℚ :=
  {x | ht x ≤ N ∧ ∃ i, size x i ∈ V N}

theorem value_count {V : ℕ → Finset ℕ} (h : Rare 1 (fun N => (V N : Set ℕ))) :
    Rare 2 (fromValues V) := by
  obtain ⟨C,hC⟩ := h
  let K := Branch × Bool × Bool
  refine ⟨Fintype.card K*C*2,?_⟩
  filter_upwards [hC,eventually_gt_atTop 0] with N hN hn
  obtain ⟨s,hs,hs'⟩ := hN
  let t := (univ : Finset K) ×ˢ (s ×ˢ range (N+1))
  refine ⟨t.image (fun k => rebuild k.1 k.2.1 k.2.2),?_,?_⟩
  · rintro x ⟨hx,i,hi⟩
    obtain ⟨k,n,hn',he⟩ := rebuild_entry x i
    exact mem_image.mpr ⟨(k,size x i,n),mem_product.mpr ⟨mem_univ _,
      mem_product.mpr ⟨hs hi,mem_range.mpr (Nat.lt_succ_of_le (hn'.trans hx))⟩⟩,he⟩
  · refine (Nat.mul_le_mul_right _ card_image_le).trans ?_
    simp only [t,card_product,card_univ,card_range]
    rw [pow_one] at hs'
    calc
      _ = Fintype.card K * (s.card * bits N) * (N+1) := by ring
      _ ≤ Fintype.card K * (C*N) * (2*N) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hs') (by omega)
      _ = _ := by ring

theorem small_den_count (S : ℕ) : Rare 2 (fromValues (fun N => range (budget S N + 2))) := by
  apply value_count
  refine ⟨1,?_⟩
  filter_upwards [((Slow.budget_slow S).add (Slow.const 2)).savings] with N h
  exact ⟨_,Set.Subset.rfl,by simpa using h⟩

theorem code_count (S : ℕ) : Rare 2 (fun N => Set.range (decode (S := S) (N := N))) := by
  refine ⟨3,?_⟩
  filter_upwards [records_bound S] with N h
  refine ⟨(univ : Finset (Record S N)).image decode,by simp,?_⟩
  refine (Nat.mul_le_mul_right _ card_image_le).trans ?_
  rw [card_univ,sq,← mul_assoc]
  exact h

theorem rational_count {Q : Set ℚ} {S : ℕ} (hS : 0 < S) (h : Rare 2 (ratMiss Q)) :
    Rare 2 (ratMiss (Extension S Q)) := by
  apply (((h.union (value_count bad_rare)).union (small_den_count S)).union (code_count S)).mono
  filter_upwards [bad_controls S] with N hb
  rintro x ⟨hv,hx,hex⟩
  by_cases hq : x ∈ Q
  · by_cases h₁ : ∃ i, size x i ∈ badValues N
    · exact Or.inl (Or.inl (Or.inr ⟨hx,h₁⟩))
    have hh (i) : size x i ∉ badValues N := fun hi => h₁ ⟨i,hi⟩
    have hk := hb x hx hv (hh .zero) (fun i => Or.inl (hh i))
    by_cases hd : x.den < budget S N + 2
    · exact Or.inl (Or.inr ⟨hx,.infty,by simpa [size,entry] using hd⟩)
    have hm := budget_mono S hx
    have hd' : budget S (ht x) < x.den := by omega
    have hc : Collision S x := by
      by_contra hn
      exact hex ⟨hq,hk,Or.inr ⟨hd',by omega,hn⟩⟩
    obtain ⟨w,hw⟩ := encode_collision hS hk hx hd' hc
    exact Or.inr ⟨w,hw.symm⟩
  exact Or.inl (Or.inl (Or.inl ⟨hv,hx,hq⟩))

end Adelic
