module

public import Mathlib

@[expose] public section
noncomputable section
namespace OnoSums

open IntermediateField Polynomial

abbrev A := algebraicClosure ℚ ℂ
abbrev Paired := Subalgebra A (ℂ × ℂ)

section
variable {I : Type} [Fintype I]

/-- A family of coefficient evaluations separating the cusp space. -/
def Separates (u : ℕ+ → I → A) :=
  ∀ f : (I → A) →ₗ[A] A, (∀ n, f (u n) = 0) → f = 0

end

/-- Finite algebraic test row. The none entry is the constant term.
The two projection columns refer to the odd self twist for a CM form. -/
def vanishingRow {I U H : Type} [Fintype I] [DecidableEq U]
    (label : I → U ⊕ H) (h : A) (u mu nu c d : I → A) : Option U → A
  | none => h + ∑ i, u i *
      (Sum.elim (fun _ => c i / d i) (fun _ => -c i / ((2 : ℕ) : A)) (label i) * nu i - mu i)
  | some k => ∑ i, (u i * nu i) *
      (Sum.elim (fun j => Pi.single j (1 / d i)) (fun _ => 0) (label i) : U → A) k

/-- Simultaneous evaluation of polynomial expressions at a point and its translate.
The first coordinate being zero forces the second to vanish. -/
def Preserves (R : Paired) : Prop := ∀ z ∈ R, z.1 = 0 → z.2 = 0

/-- Clear a common nonzero denominator fixed by the translation. -/
def regular (R : Paired) (z : ℂ × ℂ) : Prop :=
  ∃ d : ℂ, d ≠ 0 ∧ (d,d) ∈ R ∧ (d,d) * z ∈ R

variable {R : Paired} {x y : ℂ × ℂ}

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

theorem regular.imp (hx : regular R x) (h : Preserves R) (hz : x.1 = 0) : x.2 = 0 := by
  obtain ⟨d,hd,_,k⟩ := hx
  have hh := h _ k (show d*x.1 = 0 by rw [hz,mul_zero])
  exact (mul_eq_zero.mp (show d*x.2 = 0 from hh)).resolve_left hd

def fixed (R : Paired) : IntermediateField A ℂ where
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

theorem transfer_sum {s : Finset ℕ} {f g : ℕ → ℂ}
    (h : ∀ i ∈ s, regular R (f i,g i)) :
    regular R (∑ i ∈ s, f i, ∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact of_mem R.zero_mem
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem transfer_poly {K : IntermediateField A ℂ} (f : K[X])
    (hf : ∀ i, (f.coeff i : ℂ) ∈ fixed R) {z z' : ℂ}
    (hzz : (z,z') ∈ R) (h : Preserves R) (h0 : aeval z f = 0) : aeval z' f = 0 := by
  apply regular.imp (x := (aeval z f,aeval z' f)) _ h h0
  rw [aeval_eq_sum_range,aeval_eq_sum_range]
  refine transfer_sum fun i _ => ?_
  exact regular.mul (show regular R ((f.coeff i : ℂ),(f.coeff i : ℂ)) from hf i)
    (of_mem (R.pow_mem hzz i))

theorem finite_support {ι : Type} (F : ι → IntermediateField A ℂ)
    (f : (⨆ i, F i : IntermediateField A ℂ)[X]) :
    ∃ s : Finset ι, ∀ j, (f.coeff j : ℂ) ∈ ⨆ i ∈ s, F i := by
  classical
  choose S hS using fun j => exists_finset_of_mem_iSup (f.coeff j).property
  refine ⟨f.support.biUnion S, fun j => ?_⟩
  by_cases hj : j ∈ f.support
  · have hle : (⨆ i ∈ S j, F i) ≤ ⨆ i ∈ f.support.biUnion S, F i :=
      iSup_le fun i => iSup_le fun hi =>
        le_iSup₂_of_le i (Finset.mem_biUnion.mpr ⟨j,hj,hi⟩) le_rfl
    exact hle (hS j)
  rw [notMem_support_iff.mp hj]
  exact IntermediateField.zero_mem _

end OnoSums
