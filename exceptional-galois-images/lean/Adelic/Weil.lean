module

public import Adelic.Frame

@[expose] public section
noncomputable section
namespace Adelic
open Finset Signed

namespace Signed
variable {K : Type} [Field K] [CharZero K]

/-- The term of degree zero need not be supplied by point counts. -/
theorem positive {a b : K →₀ ℤ} (h : ∀ n, trace a (n+1) = trace b (n+1))
    (x : K) (hx : x ≠ 0) : a x = b x := by
  classical
  let s := a.support ∪ b.support
  let e := (Fintype.equivFin s).symm
  let f (i : Fin (Fintype.card s)) : K := (e i).val
  let v (i : Fin (Fintype.card s)) : K := ((a (f i) : K) - b (f i)) * f i
  have he : v = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      (f := f) (Subtype.val_injective.comp e.injective)
    intro j
    have hj := h j.val
    rw [trace_on (s := s) subset_union_left,trace_on (s := s) subset_union_right,
      ← Equiv.sum_comp e,← Equiv.sum_comp e (fun x : s => (b x : K)*x.val^(j.val+1))] at hj
    simp only [v,mul_assoc,← pow_succ',sub_mul,sum_sub_distrib]
    exact sub_eq_zero.mpr hj
  by_cases ha : x ∈ s
  · obtain ⟨i,hi⟩ := e.surjective ⟨x,ha⟩
    have hi' : f i = x := congrArg Subtype.val hi
    have hz : ((a (f i) : K) - b (f i)) * f i = 0 := congrFun he i
    rw [hi'] at hz
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hx)
  · simp only [s,mem_union,Finsupp.mem_support_iff,not_or,not_not] at ha
    exact ha.1.trans ha.2.symm

end Signed

/-- The eigenvalues of the normalized faithful fibre,
with the frame multiplicity removed. -/
structure Fibre (q b : ℕ) where
  J : Type
  [finite : Fintype J]
  a : J → Qbar
  det : ∏ i, a i = 1
  deligne : ∀ i, ∀ e : Qbar →+* ℂ, ‖e (a i)‖ ≤ 1

namespace Fibre
attribute [instance] finite
variable {q b : ℕ} (U : Fibre q b)

theorem pure (i : U.J) (e : Qbar →+* ℂ) : ‖e (U.a i)‖ = 1 := by
  classical
  have he : ∏ j, ‖e (U.a j)‖ = 1 := by rw [← norm_prod,← map_prod,U.det,map_one,norm_one]
  by_contra h
  have hl := (U.deligne i e).lt_of_ne h
  have hl' : ∏ j, ‖e (U.a j)‖ ≤ ‖e (U.a i)‖ := by
    rw [← mul_prod_erase _ _ (mem_univ i)]
    exact mul_le_of_le_one_right (norm_nonneg _) (prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun j _ => U.deligne j e))
  exact hl.not_ge (he ▸ hl')

/-- A nonzero kernel at a closed point would have a Frobenius
eigenvalue coming from the lower-weight boundary. -/
theorem injects {V W : Type} (f : V → W) (e : Qbar →+* ℂ)
    (h : ¬Function.Injective f → ∃ i, ‖e (U.a i)‖ < 1) : Function.Injective f := by
  by_contra hn
  obtain ⟨i,hi⟩ := h hn
  exact hi.ne (U.pure i e)

def values := listValues U.a

theorem member {x : Qbar} (hx : x ∈ U.values) : ∃ i, U.a i = x := by
  simpa [values,listValues] using hx

theorem weight {x : Qbar} (hx : x ∈ U.values) (e : Qbar →+* ℂ) : ‖e x‖ = 1 := by
  obtain ⟨i,rfl⟩ := U.member hx
  exact U.pure i e

end Fibre
end Adelic
