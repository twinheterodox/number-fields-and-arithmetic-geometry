module

public import MockCoefficients.RowShear

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Monodromy
open Polynomial Finset Function
open scoped Classical

variable {S : Submodule ℂ (Row → ℂ)} {t : ℕ → ℂ}

theorem isolate_first (ht : Injective t) (hs : UpStable S t)
    (hr : ∀ f ∈ S, Regular f) {f : Row → ℂ} (hf : f ∈ S) (hn : ∃ v, f v ≠ 0) :
    ∃ q : ℂ[X], q ≠ 0 ∧ (fun v : Row => q.eval v.1) ∈ S := by
  obtain ⟨p,⟨m,hm⟩,hp⟩ := (hr f hf).second
  obtain ⟨n,hp',x,hx⟩ := attained_bound hm (by
    obtain ⟨⟨x,y⟩,h⟩ := hn
    exact ⟨x,fun h0 => h (by rw [← hp,h0,eval_zero])⟩)
  let a (v : Row) := (p v.1).coeff n
  have ha : Regular a := by
    apply regular_coeff (u := fun v : Row => p v.1) (fun v => hp' v.1)
    intro c
    simp only [hp]
    exact (hr f hf).comp (u := fun v => (v.1,c)) .fst (.scalar c)
  let g (v : Row) := a v * v.1 ^ n
  have hg : g ∈ S := by
    let u (v : Row) := (taylor v.2 (p v.1)).comp (C v.1 * X)
    have he : g = (fun v => (u v).coeff n) :=
      funext fun v => (shear_coeff (hp' v.1) v.1 v.2).symm
    rw [he]
    apply interpolate S ht (fun v => shear_bound (hp' v.1) v.1 v.2)
    intro i
    simp only [shear_eval,hp]
    exact hs f hf i
  obtain ⟨q,hq⟩ := (hr g hg).curve X (C 0)
  have hge (v : Row) : q.eval v.1 = g v := by simpa [g,a] using hq v.1
  refine ⟨q,?_,(funext hge).symm ▸ hg⟩
  intro h0
  apply hx
  have e (v : Row) : v.1 ^ n * a v = 0 := by
    rw [mul_comm]
    change g v = 0
    rw [← hge,h0,eval_zero]
  exact (Regular.fst.pow n).cancel ha (u := (1,0)) (by simp) e (x,0)

theorem leading_powers (ht : Injective t) (hu : UpStable S t) (hd : DownStable S t)
    (hr : ∀ f ∈ S, Regular f) {f : Row → ℂ} (hf : f ∈ S) (hn : ∃ v, f v ≠ 0) :
    ∃ m : ℕ, (fun v : Row => v.1 ^ m) ∈ S ∧ (fun v : Row => v.2 ^ m) ∈ S := by
  obtain ⟨q,hq,h⟩ := isolate_first ht hu hr hf hn
  let m := q.natDegree
  have he : (fun v : Row => q.coeff m * v.2 ^ m) ∈ S := by
    have h1 := interpolate S ht (fun v : Row => shear_bound (le_refl q.natDegree) v.2 v.1)
      (fun i => by simp only [shear_eval]; exact hd _ h i) m
    simpa only [comp_C_mul_X_coeff,taylor_top (show q.natDegree ≤ m from le_refl _)] using h1
  have hy : (fun v : Row => v.2 ^ m) ∈ S := by
    have hq' : q.coeff m ≠ 0 := leadingCoeff_ne_zero.mpr hq
    have hh := S.smul_mem (q.coeff m)⁻¹ he
    simpa only [Pi.smul_def,smul_eq_mul,inv_mul_cancel_left₀ hq'] using hh
  refine ⟨m,?_,hy⟩
  have h1 := interpolate S ht
    (fun v : Row => shear_bound (le_of_eq (natDegree_X_pow (R := ℂ) (n := m))) v.1 v.2)
    (fun i => by simp only [shear_eval,eval_pow,eval_X]; exact hu _ hy i) m
  simpa only [comp_C_mul_X_coeff,taylor_top (le_of_eq (natDegree_X_pow (R := ℂ) (n := m))),
    coeff_X_pow_self,one_mul] using h1

end Monodromy
end MockCoefficients
