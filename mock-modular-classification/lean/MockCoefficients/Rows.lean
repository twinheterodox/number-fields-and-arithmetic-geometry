module

public import MockCoefficients.Fields
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.BigOperators.Pi

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function

variable {ι K : Type} [Fintype ι] [Field K]

/-- If all the coordinate rows separate vectors, finitely many rows suffice to
recover every coordinate, over the field of entries. -/
theorem reconstruct [DecidableEq ι] (B : ℕ → ι → K)
    (h : ∀ c : ι → K, (∀ n, ∑ i, B n i * c i = 0) → c = 0) :
    ∃ (S : Finset ℕ) (W : ι → ℕ → K), ∀ i j,
      (∑ n ∈ S, W i n * B n j) = if i = j then 1 else 0 := by
  let e (i j : ι) : K := if i = j then 1 else 0
  have ht : Submodule.span K (Set.range B) = ⊤ := by
    by_contra hne
    obtain ⟨φ,hφ,hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    have eval (x : ι → K) : φ x = ∑ i, x i * φ (e i) := by
      conv_lhs => rw [pi_eq_sum_univ x]
      rw [map_sum]
      exact sum_congr rfl fun i _ => φ.map_smul (x i) (e i)
    have hz := h (fun i => φ (e i)) fun n => (eval (B n)).symm.trans
      (LinearMap.mem_ker.mp (hker (Submodule.subset_span (Set.mem_range_self n))))
    apply hφ
    apply LinearMap.ext
    intro x
    rw [eval]
    simp [show ∀ i, φ (e i) = 0 from fun i => congrFun hz i]
  have hex (i : ι) := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (show e i ∈ Submodule.span K (Set.range B) by rw [ht]; trivial)
  choose W hW using hex
  refine ⟨univ.biUnion fun i => (W i).support, fun i => W i, fun i j => ?_⟩
  have eq := congrFun (hW i) j
  rw [Finsupp.sum, Finset.sum_apply] at eq
  refine Eq.trans ?_ eq
  symm
  apply Finset.sum_subset (fun n hn => mem_biUnion.mpr ⟨i,mem_univ _,hn⟩)
  intro n _ hn
  simp [Finsupp.notMem_support_iff.mp hn]


theorem finite_inverse (E : IntermediateField ℚ ℂ) (B : ℕ → ι → ℂ)
    (hB : ∀ n i, B n i ∈ E)
    (hi : LinearIndependent ℂ fun i n => B n i) :
    separates E B := by
  classical
  let b (n : ℕ) (i : ι) : E := ⟨B n i,hB n i⟩
  have he (c : ι → E) (h : ∀ n, ∑ i, b n i * c i = 0) : c = 0 := by
    have hs : ∑ i, (c i : ℂ) • (fun n => B n i) = 0 := by
      funext n
      have hn := congrArg E.val (h n)
      simpa [b, Finset.sum_apply, mul_comm] using hn
    exact funext fun i => Subtype.ext (Fintype.linearIndependent_iff.mp hi _ hs i)
  obtain ⟨S,W,hw⟩ := reconstruct b he
  refine ⟨S,fun i n => W i n,fun i n => (W i n).property,fun i j => ?_⟩
  have hn := congrArg E.val (hw i j)
  simpa [b, apply_ite] using hn


/-- Recover the coordinates of an arbitrary form from its positive rows, then
descend every other algebraic row, including rows at the other cusps. -/
theorem descend (E : IntermediateField ℚ ℂ) (B : ℕ → ι → ℂ)
    (hB : ∀ n i, B n i ∈ E) (hi : LinearIndependent ℂ fun i n => B n i)
    (x : ι → ℂ) (hx : ∀ n, ∑ i, B n i * x i ∈ E)
    (u : ι → ℂ) (hu : ∀ i, u i ∈ E) : ∑ i, u i * x i ∈ E := by
  classical
  obtain ⟨S,W,hw,he⟩ := finite_inverse E B hB hi
  apply E.sum_mem
  intro i _
  apply E.mul_mem (hu i)
  rw [← extraction S W B he x i]
  exact E.sum_mem fun j _ => E.mul_mem (hw i j) (hx j)

theorem polar_descent {P : Type} {K : IntermediateField ℚ ℂ}
    (B : ℕ → ι → ℂ) (D : P → ι → ℂ)
    (hB : ∀ n i, B n i ∈ K) (hD : ∀ p i, D p i ∈ K)
    (hi : LinearIndependent ℂ fun i n => B n i)
    (x : ι → ℂ) (a : ℕ → ℂ) (v : P → ℂ) (r : ℕ)
    (ha : ∀ n, ∑ i, B n i * x i = (n+1 : ℂ)^(r+1) * a n)
    (hv : ∀ p, ∃ c : ℂ, c ∈ K ∧ c ≠ 0 ∧ (∑ i, D p i * x i) = c * v p) :
    generated K v ≤ generated K a := by
  have hk : K ≤ generated K a := le_sup_left
  apply sup_le hk
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨p,rfl⟩
  obtain ⟨c,ck,cn,hc⟩ := hv p
  have hm (n : ℕ) : ∑ i, B n i * x i ∈ generated K a := by
    rw [ha]
    apply (generated K a).mul_mem
    · exact (generated K a).pow_mem ((generated K a).add_mem
        (natCast_mem _ n) (one_mem _)) (r+1)
    · exact (show IntermediateField.adjoin ℚ (Set.range a) ≤ generated K a from le_sup_right)
        (IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self n))
  have hd := descend (generated K a) B (fun n i => hk (hB n i)) hi x hm (D p)
    (fun i => hk (hD p i))
  rw [hc] at hd
  simpa [cn] using (generated K a).div_mem hd (hk ck)

end MockCoefficients
