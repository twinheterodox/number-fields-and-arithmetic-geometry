module

public import OnoSums.Selections

@[expose] public section
noncomputable section
namespace OnoSums

/-- On a projective orbit a cleared denominator need not be fixed.
Both denominator evaluations must be nonzero. -/
def rationalPair (R : Paired) (a b : ℂ) : Prop :=
  ∃ d e : ℂ, d ≠ 0 ∧ e ≠ 0 ∧ (d,e) ∈ R ∧ (d*a,e*b) ∈ R

namespace rationalPair
variable {R : Paired} {a b x y : ℂ}

theorem direct (ha : (a,b) ∈ R) : rationalPair R a b :=
  ⟨1,1,one_ne_zero,one_ne_zero,R.one_mem,by simpa using ha⟩

theorem add (ha : rationalPair R a b) (hx : rationalPair R x y) :
    rationalPair R (a+x) (b+y) := by
  obtain ⟨d,e,hd,he,h,h'⟩ := ha
  obtain ⟨f,g,hf,hg,k,k'⟩ := hx
  refine ⟨d*f,e*g,mul_ne_zero hd hf,mul_ne_zero he hg,R.mul_mem h k,?_⟩
  have hh := R.add_mem (R.mul_mem k h') (R.mul_mem h k')
  convert hh using 1
  ext <;> simp <;> ring

theorem mul (ha : rationalPair R a b) (hx : rationalPair R x y) :
    rationalPair R (a*x) (b*y) := by
  obtain ⟨d,e,hd,he,h,h'⟩ := ha
  obtain ⟨f,g,hf,hg,k,k'⟩ := hx
  refine ⟨d*f,e*g,mul_ne_zero hd hf,mul_ne_zero he hg,R.mul_mem h k,?_⟩
  rw [mul_mul_mul_comm d f,mul_mul_mul_comm e g]
  exact R.mul_mem h' k'

theorem sub (ha : rationalPair R a b) (hx : rationalPair R x y) :
    rationalPair R (a-x) (b-y) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  have hn : rationalPair R (-1) (-1) := direct (R.neg_mem R.one_mem)
  simpa using ha.add (hn.mul hx)

theorem ratio (h : (a,b) ∈ R) (k : (x,y) ∈ R) (hx : x ≠ 0) (hy : y ≠ 0) :
    rationalPair R (a/x) (b/y) :=
  ⟨x,y,hx,hy,k,by rwa [mul_div_cancel₀ _ hx,mul_div_cancel₀ _ hy]⟩

theorem imp (ha : rationalPair R a b) (hp : Preserves R) (hz : a = 0) : b = 0 := by
  obtain ⟨d,e,_,he,_,h⟩ := ha
  exact (mul_eq_zero.mp (show e*b = 0 from hp _ h (by simp [hz]))).resolve_left he

open MvPolynomial

theorem eval_pair {I : Type} {u v : I → ℂ} (h : ∀ i, rationalPair R (u i) (v i))
    (p : MvPolynomial I A) : rationalPair R (aeval u p) (aeval v p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C,aeval_C]
    exact direct (R.algebraMap_mem c)
  | add p q hp hq =>
    rw [map_add,map_add]
    exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul,map_mul,aeval_X,aeval_X]
    exact hp.mul (h i)

theorem independent {I : Type} {x : I → ℂ}
    (h : ∀ y : I → ℂ, (∀ i, y i ≠ 0) →
      ∃ R : Paired, Preserves R ∧ ∀ i, rationalPair R (x i) (y i)) :
    AlgebraicIndependent A x := by
  rw [algebraicIndependent_iff_injective_aeval]
  intro p q hp
  apply MvPolynomial.map_injective _ (algebraMap A ℂ).injective
  apply MvPolynomial.funext_set (fun _ => ({0}ᶜ : Set ℂ))
    (fun _ => (Set.finite_singleton 0).infinite_compl)
  intro y hy
  obtain ⟨R,hr,hp'⟩ := h y (fun i => hy i (Set.mem_univ i))
  rw [eval_map,eval_map]
  exact sub_eq_zero.mp (((eval_pair hp' p).sub (eval_pair hp' q)).imp hr (sub_eq_zero.mpr hp))

end rationalPair
end OnoSums
