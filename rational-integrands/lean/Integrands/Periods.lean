module

public import Integrands.Definitions

/- Adapted from twinheterodox, period-dimension, f0185f9d6f930c8e66383955f6a7066f34e69ad9. -/
@[expose] public section
noncomputable section
namespace Integrands
open IntermediateField MvPolynomial

/-- Clear a common nonzero denominator fixed by the translation. -/
def regular (R : EvalPair) (z : ℂ × ℂ) : Prop :=
  ∃ d : ℂ, d ≠ 0 ∧ (d,d) ∈ R ∧ (d,d) * z ∈ R

variable {R : EvalPair} {x y : ℂ × ℂ}

theorem of_mem {z : ℂ × ℂ} (h : z ∈ R) : regular R z := by
  refine ⟨1,one_ne_zero,R.one_mem,?_⟩
  change 1 * z ∈ R
  simpa using h

theorem regular.mul (hx : regular R x) (hy : regular R y) : regular R (x*y) := by
  obtain ⟨d,hd,hd',h⟩ := hx
  obtain ⟨e,he,he',k⟩ := hy
  refine ⟨d*e,mul_ne_zero hd he,R.mul_mem hd' he',?_⟩
  change ((d,d) * (e,e)) * (x*y) ∈ R
  rw [mul_mul_mul_comm]
  exact R.mul_mem h k

theorem regular.add (hx : regular R x) (hy : regular R y) : regular R (x+y) := by
  obtain ⟨d,hd,hd',h⟩ := hx
  obtain ⟨e,he,he',k⟩ := hy
  refine ⟨d*e,mul_ne_zero hd he,R.mul_mem hd' he',?_⟩
  change ((d,d) * (e,e)) * (x+y) ∈ R
  rw [mul_add,mul_comm (d,d) (e,e),mul_assoc,mul_comm (e,e) (d,d),mul_assoc (d,d) (e,e)]
  exact R.add_mem (R.mul_mem he' h) (R.mul_mem hd' k)

theorem regular.imp (hx : regular R x) (h : relations R) (hz : x.1 = 0) : x.2 = 0 := by
  obtain ⟨d,hd,_,k⟩ := hx
  have hh := h _ k (show d*x.1 = 0 by rw [hz,mul_zero])
  exact (mul_eq_zero.mp (show d*x.2 = 0 from hh)).resolve_left hd

def fixed (R : EvalPair) : IntermediateField A ℂ where
  carrier := {z | regular R (z,z)}
  mul_mem' := fun {a b} (h : regular R (a,a)) (k : regular R (b,b)) => h.mul k
  add_mem' := fun {a b} (h : regular R (a,a)) (k : regular R (b,b)) => h.add k
  algebraMap_mem' := fun a => of_mem (R.algebraMap_mem a)
  inv_mem' := by
    intro z (h : regular R (z,z))
    change regular R (z⁻¹,z⁻¹)
    by_cases hz : z = 0
    · rw [hz,inv_zero]
      exact of_mem R.zero_mem
    obtain ⟨d,hd,h1,h2⟩ := h
    refine ⟨d*z,mul_ne_zero hd hz,h2,?_⟩
    change (d*z*z⁻¹,d*z*z⁻¹) ∈ R
    rwa [mul_inv_cancel_right₀ hz]

variable {S : Set ℂ} {I : Type}

/-- Finitely many generators suffice to keep every coefficient fixed. -/
theorem polynomial_support (p : MvPolynomial I (adjoin A S)) :
    ∃ s : Finset ℂ, (s : Set ℂ) ⊆ S ∧
      ∀ (R : EvalPair), (∀ a ∈ s, a ∈ fixed R) →
        ∀ u v : I → ℂ, (∀ i, (u i,v i) ∈ R) → regular R (aeval u p, aeval v p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨s,hs,hc⟩ := exists_finset_of_mem_adjoin c.property
    refine ⟨s,hs,?_⟩
    intro R hr u v _
    rw [aeval_C,aeval_C]
    exact (IntermediateField.adjoin_le_iff.mpr (show (s : Set ℂ) ⊆ fixed R from
      fun _ h => hr _ h)) hc
  | add p q hp hq =>
    obtain ⟨s,hs,ps⟩ := hp
    obtain ⟨t,ht,qt⟩ := hq
    refine ⟨s ∪ t,by simpa using Set.union_subset hs ht,?_⟩
    intro R hr u v huv
    rw [map_add,map_add]
    exact (ps R (fun i hi => hr i (Finset.mem_union_left _ hi)) u v huv).add
      (qt R (fun i hi => hr i (Finset.mem_union_right _ hi)) u v huv)
  | mul_X p i hp =>
    obtain ⟨s,hs,ps⟩ := hp
    refine ⟨s,hs,?_⟩
    intro R hr u v huv
    rw [map_mul,map_mul,aeval_X,aeval_X]
    exact (ps R hr u v huv).mul (of_mem (huv i))

def moves (S : Set ℂ) (x : I → ℂ) : Prop :=
  ∀ s : Finset ℂ, (s : Set ℂ) ⊆ S → ∀ y : I → ℂ, (∀ i, y i ≠ 0) →
    ∃ R : EvalPair, relations R ∧ (∀ a ∈ s, a ∈ fixed R) ∧ ∀ i, (x i,y i) ∈ R

theorem moves.independent {x : I → ℂ} (h : moves S x) :
    AlgebraicIndependent (adjoin A S) x := by
  rw [algebraicIndependent_iff_injective_aeval]
  intro p q hp
  obtain ⟨s,hs,ps⟩ := polynomial_support (p-q)
  apply MvPolynomial.map_injective _ (algebraMap (adjoin A S) ℂ).injective
  apply MvPolynomial.funext_set (fun _ => ({0}ᶜ : Set ℂ))
    (fun _ => (Set.finite_singleton 0).infinite_compl)
  intro y hy
  obtain ⟨R,hr,hf,hm⟩ := h s hs y (fun i => hy i (Set.mem_univ i))
  rw [eval_map,eval_map]
  apply sub_eq_zero.mp
  have k := ps R hf x y hm
  rw [map_sub,map_sub] at k
  exact k.imp hr (sub_eq_zero.mpr hp)


section
variable {B : Set Plane} {x : Plane}

theorem stable.change₀ (h : stable B E) (hx : x ∈ B) (hn : x 1 ≠ 0) (a : ℂ) :
    ![a,x 1] ∈ B := by
  have e : x + ((a - x 0) / x 1) • E.mulVec x = ![a,x 1] := by
    ext i
    fin_cases i <;> simp [E,dotProduct,Fin.sum_univ_two,div_mul_cancel₀ _ hn]
  rw [← e]
  exact h x hx _

theorem stable.change₁ (h : stable B F) (hx : x ∈ B) (hn : x 0 ≠ 0) (a : ℂ) :
    ![x 0,a] ∈ B := by
  have e : x + ((a - x 1) / x 0) • F.mulVec x = ![x 0,a] := by
    ext i
    fin_cases i <;> simp [F,dotProduct,Fin.sum_univ_two,div_mul_cancel₀ _ hn]
  rw [← e]
  exact h x hx _

theorem either_ne {y : Plane} (h : y ≠ 0) : y 0 ≠ 0 ∨ y 1 ≠ 0 := by
  by_contra! hh
  apply h
  ext i
  fin_cases i
  · exact hh.1
  · exact hh.2

theorem plane_orbit (he : stable B E) (hf : stable B F) (hx : x ∈ B)
    (hn : x ≠ 0) (y : Plane) (hy : y ≠ 0) : y ∈ B := by
  have one : ![(1:ℂ),1] ∈ B := by
    rcases either_ne hn with h|h
    · exact he.change₀ (hf.change₁ hx h 1) one_ne_zero 1
    · exact hf.change₁ (he.change₀ hx h 1) one_ne_zero 1
  have eq : ![y 0,y 1] = y := by ext i; fin_cases i <;> rfl
  rw [← eq]
  rcases either_ne hy with h|h
  · exact hf.change₁ (he.change₀ one one_ne_zero (y 0)) h (y 1)
  · exact he.change₀ (hf.change₁ one one_ne_zero (y 1)) h (y 0)


end

end Integrands
