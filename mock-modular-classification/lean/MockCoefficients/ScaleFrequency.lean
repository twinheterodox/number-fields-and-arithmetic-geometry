module

public import MockCoefficients.Dilation
public import MockCoefficients.ExpansionDensity

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Eigenforms
open Finset Filter UpperHalfPlane
open scoped Classical ComplexConjugate ModularForm Modular
variable {r M N : ℕ}

open Density Filter
open scoped Topology
variable {d q b : ℕ} {P Q : ℕ → Prop}

theorem multiple_in_class {m : ℕ} (h : m ≡ d*b [MOD d*q]) : d ∣ m := by
  have he := h.of_dvd (dvd_mul_right d q)
  exact Nat.dvd_of_mod_eq_zero (Eq.trans he (Nat.mod_eq_zero_of_dvd (dvd_mul_right ..)))

theorem scaled_count (hd : 0 < d) (h : ∀ n : ℕ, 0 < n → (Q (d*n) ↔ P n)) (X : ℕ) :
    count (along (d*q) (d*b) Q) (d*X) = count (along q b P) X := by
  rw [count_card,count_card,Nat.cast_inj]
  symm
  refine Finset.card_bij (fun i _ => d*(i+1)-1) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi,he,ht⟩ := mem_filter.mp hi
    have hu := Nat.mul_le_mul_left d (show i+1 ≤ X from mem_range.mp hi)
    have hv : 0 < d*(i+1) := Nat.mul_pos hd (Nat.succ_pos i)
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    rw [Nat.sub_add_cancel hv]
    exact ⟨he.mul_left' d,(h _ (Nat.succ_pos i)).mpr ht⟩
  · intro i _ j _ he
    have hi : 0 < d*(i+1) := Nat.mul_pos hd (Nat.succ_pos i)
    have hj : 0 < d*(j+1) := Nat.mul_pos hd (Nat.succ_pos j)
    have hmul : d*(i+1) = d*(j+1) := by omega
    exact Nat.succ.inj (mul_right_injective₀ hd.ne' hmul)
  · intro j hj
    obtain ⟨hj,he,ht⟩ := mem_filter.mp hj
    obtain ⟨m,hm⟩ := multiple_in_class he
    have hm' : 0 < m := Nat.pos_of_mul_pos_left (show 0 < d*m by rw [← hm]; exact Nat.succ_pos j)
    have hl : d*m ≤ d*X := hm ▸ (show j+1 ≤ d*X from mem_range.mp hj)
    have hu := (Nat.le_of_mul_le_mul_left hl hd)
    rw [hm] at he ht
    refine ⟨m-1,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,?_⟩
    · rw [Nat.sub_add_cancel hm']
      exact ⟨Nat.ModEq.mul_left_cancel' hd.ne' he,(h _ hm').mp ht⟩
    · rw [Nat.sub_add_cancel hm',← hm,Nat.add_sub_cancel]

theorem scaled_frequency (hd : 0 < d) (h : ∀ n : ℕ, 0 < n → (Q (d*n) ↔ P n)) (X : ℕ) :
    relativeFreq (d*q) (d*b) Q (d*X) = relativeFreq q b P X := by
  have hr := scaled_count (q := q) (b := b) (P := fun _ => True) (Q := fun _ => True)
    hd (fun _ _ => Iff.rfl) X
  have hh (m u : ℕ) : along m u (fun _ => True) = (fun n => n ≡ u [MOD m]) := by
    funext n
    simp [along]
  rw [hh,hh] at hr
  rw [relativeFreq,relativeFreq,scaled_count hd h,hr]

end Eigenforms
end MockCoefficients
