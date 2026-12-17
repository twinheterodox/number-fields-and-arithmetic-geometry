module

public import MockCoefficients.RowPolynomial

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Monodromy
open Polynomial Finset Function
open scoped Classical

variable {Z : Type} {n : ℕ} {p : Z → ℂ[X]}

theorem zero_on_sequence (q : ℂ[X]) {t : ℕ → ℂ} (ht : Injective t)
    (h : ∀ i, q.eval (t i) = 0) : q = 0 := by
  apply eq_zero_of_infinite_isRoot
  exact (Set.infinite_range_of_injective ht).mono (by rintro _ ⟨i,rfl⟩; exact h i)

theorem interpolate (S : Submodule ℂ (Z → ℂ)) {t : ℕ → ℂ} (ht : Injective t)
    (hp : ∀ z, (p z).natDegree ≤ n)
    (h : ∀ i, (fun z => (p z).eval (t i)) ∈ S) (j : ℕ) :
    (fun z => (p z).coeff j) ∈ S := by
  by_cases hj : j ≤ n
  · by_contra ha
    obtain ⟨L,hL,hS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ha inferInstance
    let a (i : ℕ) : Z → ℂ := fun z => (p z).coeff i
    let q : ℂ[X] := ∑ i ∈ range (n+1), C (L (a i)) * X ^ i
    have hq : q = 0 := by
      refine zero_on_sequence q ht ?_
      intro k
      have hm : L (fun z => (p z).eval (t k)) ∈ S.map L := ⟨_,h k,rfl⟩
      rw [hS,Submodule.mem_bot] at hm
      have he : (fun z => (p z).eval (t k)) =
          ∑ i ∈ range (n+1), t k ^ i • a i := by
        funext z
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le (hp z)),Finset.sum_apply]
        simp only [a,Pi.smul_apply,smul_eq_mul,mul_comm]
      rw [he,map_sum] at hm
      simpa only [q,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,map_smul,smul_eq_mul,
        mul_comm] using hm
    apply hL
    have he := congrArg (lcoeff ℂ j) hq
    simpa [q,map_sum,coeff_C_mul_X_pow,mem_range,Nat.lt_succ_of_le hj,a] using he
  · have he : (fun z => (p z).coeff j) = 0 :=
      funext fun z => coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hp z) (lt_of_not_ge hj))
    rw [he]
    exact S.zero_mem

def regularSpace : Submodule ℂ (Row → ℂ) where
  carrier := {f | Regular f}
  zero_mem' := .scalar 0
  add_mem' h k := Regular.add h k
  smul_mem' c _ h := (Regular.scalar c).mul h

theorem regular_coeff {u : Row → ℂ[X]} (hu : ∀ z, (u z).natDegree ≤ n)
    (h : ∀ t, Regular fun z => (u z).eval t) (j : ℕ) :
    Regular fun z => (u z).coeff j :=
  interpolate regularSpace (Nat.cast_injective (R := ℂ)) hu (fun i => h i) j

end Monodromy
end MockCoefficients
