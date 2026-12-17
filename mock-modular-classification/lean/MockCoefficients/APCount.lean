module

public import MockCoefficients.Thin

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


namespace Density
open scoped Classical
open Filter

variable {A X d u : ℕ} {T : Set ℕ}

def hits (A X d : ℕ) := (range X).filter (fun i => d ∣ A*i+1)

theorem hits_bound (A X d : ℕ) : #(hits A X d) ≤ X / d + 1 := by
  rw [← card_range (X / d + 1)]
  refine card_le_card_of_injOn (fun i => i / d) ?_ ?_
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hi).1).le))
  intro i hi j hj heq
  have h₁ := Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hi).2
  have h₂ := Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hj).2
  have hc : A.Coprime (A*i+1) := (Nat.coprime_mul_left_add_right ..).mpr (Nat.coprime_one_right _)
  have eq : i ≡ j [MOD d] := Nat.ModEq.cancel_left_of_coprime
    (hc.symm.of_dvd_left (mem_filter.mp hi).2).gcd_eq_one
    (Nat.ModEq.add_right_cancel' 1 (h₁.trans h₂.symm))
  change i / d = j / d at heq
  calc
    i = i % d + d * (i / d) := (Nat.mod_add_div ..).symm
    _ = j % d + d * (j / d) := by rw [show i % d = j % d from eq,heq]
    _ = j := Nat.mod_add_div ..

/-- A summable reciprocal series implies a sublinear count of divisors.
The small cutoff in the proof is independent of X. -/
theorem Thin.short (h : Thin T) (hpos : ∀ d ∈ T, 0 < d) (ha : 0 < A) :
    ∀ᶠ X : ℕ in atTop, ∀ t : Finset ℕ, (↑t : Set ℕ) ⊆ T →
      (∀ d ∈ t, d ≤ A*X) → (#t : ℝ) ≤ X / 2 := by
  have ha' : 0 < (A : ℝ) := Nat.cast_pos.mpr ha
  obtain ⟨s,_,he⟩ := h.tail (show (0:ℝ) < 1 / (4*A) by positivity)
  filter_upwards [eventually_ge_atTop (4 * #s)] with X hx
  intro t ht hd
  have hq : (#(t \ s) : ℝ) ≤ X / 4 := by
    calc
      _ = ∑ _d ∈ t \ s, (1:ℝ) := by simp
      _ ≤ ∑ d ∈ t \ s, 1 / (d:ℝ) * (A*X) := by
        apply sum_le_sum
        intro d hds
        have hdt := (mem_sdiff.mp hds).1
        have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (hpos _ (ht hdt))
        rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hd',one_mul]
        exact_mod_cast hd d hdt
      _ ≤ 1 / (4*A) * (A * (X:ℝ)) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (he _ fun d hds =>
          ⟨ht (mem_sdiff.mp hds).1,(mem_sdiff.mp hds).2⟩) (by positivity)
      _ = _ := by field_simp
  have hle : (#t:ℝ) ≤ #(t \ s) + (#s:ℝ) := by
    exact_mod_cast (show #t ≤ #(t \ s) + #s by
      have := card_le_card (show t ⊆ (t \ s) ∪ s from fun x hx => by
        by_cases e : x ∈ s <;> simp [e,hx])
      exact this.trans (card_union_le ..))
  have hx' : 4 * (#s : ℝ) ≤ X := by exact_mod_cast hx
  linarith

end Density


namespace Density
open scoped Classical
open Filter

variable {A X d u : ℕ} {T : Set ℕ}

def sifted (T : Set ℕ) (A X : ℕ) := (range X).filter (fun i => ∀ d ∈ T, ¬ d ∣ A*i+1)

theorem hit_sum (X A : ℕ) (t : Finset ℕ) (hp : ∀ d ∈ t, 0 < d) :
    (#(t.biUnion (hits A X)) : ℝ) ≤ (∑ d ∈ t, 1 / (d:ℝ)) * X + #t := by
  have hle := card_biUnion_le (s := t) (t := hits A X)
  calc
    _ ≤ ∑ d ∈ t, (#(hits A X d) : ℝ) := by exact_mod_cast hle
    _ ≤ ∑ d ∈ t, (1 / (d:ℝ) * X + 1) := by
      apply sum_le_sum
      intro d hd
      have hc : (#(hits A X d) : ℝ) ≤ ↑(X / d : ℕ) + (1:ℝ) := by
        exact_mod_cast hits_bound A X d
      refine hc.trans (add_le_add_left ?_ _)
      rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (Nat.cast_pos.mpr (hp d hd))]
      exact_mod_cast Nat.div_mul_le_self X d
    _ = _ := by simp [sum_add_distrib,sum_mul]

/-- Enlarge any modulus so the corresponding progression through one
avoids a finite initial set, and at least a quarter survives the tail. -/
theorem Thin.many (ht : Thin T) (hpos : ∀ d ∈ T, 1 < d) (ha : 0 < A) :
    ∃ M : ℕ, 0 < M ∧ A ∣ M ∧
      ∀ᶠ X : ℕ in atTop, (X:ℝ) / 4 ≤ #(sifted T M X) := by
  obtain ⟨s,hs,hε⟩ := ht.tail (by norm_num : (0:ℝ) < 1/4)
  let M := A * ∏ d ∈ s, d
  have hm : 0 < M := Nat.mul_pos ha (prod_pos fun d hd => Nat.zero_lt_of_lt (hpos d (hs hd)))
  refine ⟨M,hm,dvd_mul_right ..,?_⟩
  filter_upwards [ht.short (fun d h => Nat.zero_lt_of_lt (hpos d h)) hm] with X hX
  let t := (Icc 1 (M*X)).filter fun d => d ∈ T ∧ d ∉ s
  have hts : (↑t : Set ℕ) ⊆ T \ ↑s := fun d hd => (mem_filter.mp hd).2
  have hsub : (↑t : Set ℕ) ⊆ T := fun d hd => (hts hd).1
  have hcard := hX t hsub fun d hd => (mem_Icc.mp (mem_filter.mp hd).1).2
  have hh := hit_sum X M t (fun d hd => (mem_Icc.mp (mem_filter.mp hd).1).1)
  have hb : (#(t.biUnion (hits M X)) : ℝ) ≤ 1/4 * X + X/2 :=
    hh.trans (add_le_add (mul_le_mul_of_nonneg_right (hε t hts) (Nat.cast_nonneg X)) hcard)
  have cover : range X ⊆ sifted T M X ∪ t.biUnion (hits M X) := by
    intro i hi
    by_cases h : ∀ d ∈ T, ¬ d ∣ M*i+1
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
    push Not at h
    obtain ⟨d,hd,hdi⟩ := h
    have hn : d ∉ s := by
      intro hds
      have hdM : d ∣ M := dvd_mul_of_dvd_right (dvd_prod_of_mem id hds) _
      exact (hpos d hd).not_ge (Nat.le_of_dvd Nat.one_pos
        ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hdM i)).mpr hdi))
    have hle : d ≤ M*X := (Nat.le_of_dvd (Nat.succ_pos _) hdi).trans
      (Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) hm)
    exact mem_union_right _ (mem_biUnion.mpr ⟨d,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨(hpos d hd).le,hle⟩,hd,hn⟩,mem_filter.mpr ⟨hi,hdi⟩⟩)
  have hc := (card_le_card cover).trans (card_union_le ..)
  rw [card_range] at hc
  have hc' : (X:ℝ) ≤ #(sifted T M X) + (#(t.biUnion (hits M X)):ℝ) := by exact_mod_cast hc
  linarith

end Density

end MockCoefficients
