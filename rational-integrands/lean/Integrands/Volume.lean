module

public import Integrands.Model
public import Integrands.Periods

@[expose] public section
noncomputable section
namespace Integrands
open Set

variable {m n : ℕ}

/-- One positive integer simultaneously separates all the infinitesimal rows. -/
theorem avoid (a : Fin m → Fin n → ℂ) (ha : ∀ i, ∃ j, a i j ≠ 0) :
    ∃ t : ℕ, 0 < t ∧ ∀ i, ∑ j, (t:ℂ)^j.val * a i j ≠ 0 := by
  classical
  let p : Fin m → Polynomial ℂ := fun i =>
    ∑ j : Fin n, Polynomial.C (a i j) * Polynomial.X ^ j.val
  have hn : ∀ i, p i ≠ 0 := by
    intro i h
    obtain ⟨j,hj⟩ := ha i
    have e := congrArg (fun r : Polynomial ℂ => r.coeff j.val) h
    apply hj
    simpa [p,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,Fin.val_inj] using e
  have hf := finite_iUnion (fun i => Polynomial.finite_setOfPred_isRoot (hn i))
  obtain ⟨_,⟨t,rfl⟩,ht⟩ := (infinite_range_of_injective
    (Nat.cast_injective (R := ℂ))).exists_notMem_finite (hf.insert 0)
  refine ⟨t,Nat.pos_of_ne_zero (fun h => ht (Or.inl (by simp [h]))),fun i he => ?_⟩
  apply ht
  refine Or.inr (mem_iUnion.mpr ⟨i,?_⟩)
  change (p i).eval (t:ℂ) = 0
  unfold p
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  exact (Finset.sum_congr rfl (fun j _ => mul_comm _ _)).trans he

theorem varied (t : ℕ) (f : Fin n → ℂ → ℂ) (a : Fin n → ℂ)
    (hc : ∀ j, Continuous (f j)) (hd : ∀ j, HasDerivAt (f j) (a j) 0)
    (hn : ∑ j, (t:ℂ)^j.val * a j ≠ 0) :
    (range fun x => ∑ j, (t:ℂ)^j.val * f j x).Infinite := by
  let g : ℂ → ℂ := fun x => ∑ j, (t:ℂ)^j.val * f j x
  have hg : Continuous g := continuous_finsetSum _ fun j _ => continuous_const.mul (hc j)
  have d : HasDerivAt g (∑ j, (t:ℂ)^j.val * a j) 0 :=
    HasDerivAt.fun_sum fun j _ => (hd j).const_mul _
  apply (isPreconnected_range hg).infinite_of_nontrivial
  by_contra h
  have eq : g = fun _ => g 0 :=
    funext fun x => not_nontrivial_iff.mp h (mem_range_self x) (mem_range_self 0)
  rw [eq] at d
  exact hn (d.unique (hasDerivAt_const _ _))

open IntermediateField MvPolynomial

theorem many_values {z : ℂ} {s : Set ℂ}
    (h : ∀ b : Finset ℂ, (b : Set ℂ) ⊆ s →
      {w | ∃ H : EvalPair, relations H ∧ (∀ a ∈ b, (a,a) ∈ H) ∧ (z,w) ∈ H}.Infinite) :
    Transcendental (adjoin A s) z ∧ Transcendental (FieldOf s) z := by
  have ind : AlgebraicIndependent (adjoin A s) (fun _ : Unit => z) := by
    rw [algebraicIndependent_iff_injective_aeval]
    intro p q hp
    obtain ⟨b,hb,ps⟩ := polynomial_support (p-q)
    apply MvPolynomial.map_injective _ (algebraMap (adjoin A s) ℂ).injective
    apply MvPolynomial.funext_set _ (fun _ => h b hb)
    intro y hy
    obtain ⟨H,hr,hf,hm⟩ := hy () (mem_univ _)
    rw [eval_map,eval_map]
    apply sub_eq_zero.mp
    have k := ps H (fun a ha => of_mem (hf a ha)) (fun _ => z) y (by rintro ⟨⟩; exact hm)
    rw [map_sub,map_sub] at k
    exact k.imp hr (sub_eq_zero.mpr hp)
  exact ⟨ind.transcendental (),ind.algebraicClosure.transcendental ()⟩

theorem merge {H : EvalPair} (t : ℕ) (a b : Fin n → ℂ) (h : ∀ j, (a j,b j) ∈ H) :
    (∑ j, (t:ℂ)^j.val * a j, ∑ j, (t:ℂ)^j.val * b j) ∈ H := by
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact H.zero_mem
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    have step : ((t:ℂ)^j.val * a j,(t:ℂ)^j.val * b j) ∈ H := by
      have k := H.mul_mem (H.pow_mem (H.natCast_mem t) j.val) (h j)
      convert k using 1
    exact H.add_mem step ih

end Integrands
