module

public import MockCoefficients.ExpansionDensity

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


namespace Density
open Filter
open scoped Classical

variable {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι]

theorem separate {x : ℂ} (hx : x ∉ K) :
    ∃ f : Module.Dual K ℂ, f x ≠ 0 ∧ ∀ z ∈ K, f z = 0 := by
  let U := LinearMap.range (Algebra.linearMap K ℂ)
  have hx' : x ∉ U := by
    rintro ⟨y,rfl⟩
    exact hx y.property
  obtain ⟨f,hf,hg⟩ := U.exists_dual_map_eq_bot_of_notMem hx' inferInstance
  refine ⟨f,hf,fun z hz => ?_⟩
  have hm : f z ∈ U.map f := ⟨z,⟨⟨z,hz⟩,rfl⟩,rfl⟩
  rwa [hg,Submodule.mem_bot] at hm

def row (B c : ι → ℂ) := ∑ i, B i * c i

theorem row_map (f : Module.Dual K ℂ) (B c : ι → ℂ) (h : ∀ i, B i ∈ K) :
    row B (fun i => (f (c i) : ℂ)) = (f (row B c) : ℂ) := by
  unfold row
  rw [map_sum, IntermediateField.coe_sum]
  refine sum_congr rfl fun i _ => ?_
  exact (congrArg (fun z : K => (z : ℂ)) (f.map_smul (⟨B i,h i⟩ : K) (c i))).symm

/-- Apply one linear functional to all the basis coefficients. The pole row
survives. Every surviving positive term detects a transcendental coefficient. -/
theorem detect_pole {P c : ι → ℂ} {B : ℕ → ι → ℂ} {a w : ℕ → ℂ}
    (hP : ∀ i, P i ∈ K) (hB : ∀ n i, B n i ∈ K)
    (hp : row P c ∉ K) (hw : ∀ n, w n ∈ K) (he : ∀ n, row (B n) c = w n * a n) :
    ∃ d : ι → ℂ, row P d ≠ 0 ∧ ∀ n, row (B n) d ≠ 0 → a n ∉ K := by
  obtain ⟨f,hf,hk⟩ := separate hp
  refine ⟨fun i => (f (c i) : ℂ),?_,fun n hn ha => hn ?_⟩
  · rw [row_map f P c hP]
    exact_mod_cast hf
  rw [row_map f _ c (hB n),he n,hk _ (K.mul_mem (hw n) ha)]
  rfl

end Density


namespace Density
open Filter
open scoped Classical
variable {ι : Type} [Fintype ι]

theorem abundant_progression {P : ℕ → Prop} {q r : ℕ} (hq : 0 < q)
    (h : ∀ᶠ n : ℕ in atTop, n ≡ r [MOD q] → P n) : Abundant P := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let s := q * (N+1) + r
  have hs : N < s := lt_of_lt_of_le (Nat.le_mul_of_pos_left _ hq : N+1 ≤ q*(N+1))
    (Nat.le_add_right ..)
  apply Abundant.of_block (show 0 < s+q by omega) (show (0:ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop 1] with X hX
  rw [count_card,one_mul]
  apply Nat.cast_le.mpr
  conv_lhs => rw [← card_range X]
  refine card_le_card_of_injOn (fun i => s+q*i-1) ?_ ?_
  · intro i hi
    have h₁ := Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) hq
    have h₂ : s ≤ s * X := Nat.le_mul_of_pos_right _ hX
    refine mem_filter.mpr ⟨mem_range.mpr (show s+q*i-1 < (s+q)*X by rw [add_mul]; omega),?_⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ s + q*i)]
    apply hN _ (by omega)
    rw [add_comm]
    exact Nat.ModEq.modulus_mul_add.trans Nat.ModEq.modulus_mul_add
  intro i _ j _ he
  change s+q*i-1 = s+q*j-1 at he
  exact Nat.eq_of_mul_eq_mul_left hq (by omega)

/-- A pole in any algebraic Fourier coordinate of the basis suffices.
Here the analytic input concerns complex linear combinations, independently
of the original coefficient sequence. -/
theorem polar_abundance {P c : ι → ℂ} {B : ℕ → ι → ℂ} {a w : ℕ → ℂ}
    (hP : ∀ i, P i ∈ algebraicClosure ℚ ℂ)
    (hB : ∀ n i, B n i ∈ algebraicClosure ℚ ℂ)
    (hp : Transcendental ℚ (row P c))
    (hw : ∀ n, w n ∈ algebraicClosure ℚ ℂ) (he : ∀ n, row (B n) c = w n * a n)
    (h : ∀ d, row P d ≠ 0 → ∃ q r : ℕ, 0 < q ∧
      ∀ᶠ n : ℕ in atTop, n ≡ r [MOD q] → row (B (n-1)) d ≠ 0) :
    Abundant (transcends a) := by
  obtain ⟨d,hd,ht⟩ := detect_pole hP hB (fun e => hp (mem_algebraicClosure_iff.mp e)) hw he
  obtain ⟨q,r,hq,hr⟩ := h d hd
  exact abundant_progression (r := r) hq (hr.mono fun n hn hc ha =>
    ht _ (hn hc) (mem_algebraicClosure_iff.mpr ha))

end Density

end MockCoefficients
