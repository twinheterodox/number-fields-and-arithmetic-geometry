module

public import OnoSums.Independence

@[expose] public section
noncomputable section
namespace OnoSums

open Polynomial

def Scaled (z x : ℂ) : Prop := ∃ a : A, x = (a : ℂ) * z

namespace Scaled

variable {z x y : ℂ}

theorem sub (hx : Scaled z x) (hy : Scaled z y) : Scaled z (x-y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a-b,(sub_mul _ _ _).symm⟩

theorem mul (a : A) (hx : Scaled z x) : Scaled z ((a:ℂ)*x) := by
  obtain ⟨b,rfl⟩ := hx
  exact ⟨a*b,(mul_assoc _ _ _).symm⟩

theorem sum {I : Type} [Fintype I] {v : I → ℂ} (hv : ∀ i, Scaled z (v i)) :
    Scaled z (∑ i, v i) := by
  choose a ha using hv
  refine ⟨∑ i, a i,?_⟩
  simp_rw [ha]
  change _ = algebraMap A ℂ (∑ i, a i) * z
  rw [map_sum, Finset.sum_mul]
  rfl

theorem linear {I : Type} [Fintype I] (u : I → A) {v : I → ℂ} (hv : ∀ i, Scaled z (v i)) :
    Scaled z (row u v) :=
  sum fun i => mul (u i) (hv i)

/-- Recover all period coefficients from r+1 algebraic arguments,
without dividing by a possibly zero endpoint value. -/
theorem interpolate {r : ℕ} {v : Fin (r+1) → A} (hv : Function.Injective v)
    {P : ℂ[X]} (hp : P.degree < ↑(r+1 : ℕ))
    (he : ∀ i, Scaled z (P.eval (v i : ℂ))) (n : ℕ) : Scaled z (P.coeff n) := by
  choose a ha using he
  let Q := Lagrange.interpolate Finset.univ v a
  let f := algebraMap A ℂ
  have hq : Q.degree < (Finset.univ : Finset (Fin (r+1))).card :=
    Lagrange.degree_interpolate_lt a hv.injOn
  have hw : Function.Injective (f ∘ v) := (algebraMap A ℂ).injective.comp hv
  have h : P = C z * Q.map f := by
    apply Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hw.injOn
    · simpa only [Finset.card_univ,Fintype.card_fin] using hp
    · refine lt_of_le_of_lt (degree_mul_le _ _) ?_
      refine lt_of_le_of_lt (add_le_add degree_C_le degree_map_le) ?_
      rwa [zero_add]
    intro i hi
    rw [Function.comp_apply,eval_mul,eval_C,eval_map_apply,
      show Q.eval (v i) = a i from Lagrange.eval_interpolate_at_node a hv.injOn hi,mul_comm]
    exact ha i
  refine ⟨Q.coeff n,?_⟩
  rw [h,coeff_C_mul,coeff_map,mul_comm]
  rfl

end Scaled
end OnoSums
