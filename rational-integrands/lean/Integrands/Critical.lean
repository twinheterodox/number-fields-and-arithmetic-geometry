module

public import Integrands.Definitions

/- Adapted from twinheterodox, period-dimension, f0185f9d6f930c8e66383955f6a7066f34e69ad9. -/
@[expose] public section
noncomputable section
namespace Integrands
section
open MvPolynomial

variable {K : IntermediateField A ℂ} {I : Type} {x y : I → ℂ}

theorem scale_independent (h : AlgebraicIndependent K x)
    (hs : ∀ i, ∃ c : K, c ≠ 0 ∧ y i = (c : ℂ) * x i) :
    AlgebraicIndependent K y := by
  choose c hc he using hs
  let f : I → MvPolynomial I K := fun i => C (c i) * X i
  let g : I → MvPolynomial I K := fun i => C ((c i)⁻¹) * X i
  have e : (aeval x).comp (aeval f) = (aeval y : MvPolynomial I K →ₐ[K] ℂ) := by
    ext i
    simp [f,he,IntermediateField.algebraMap_apply]
  have ef : (aeval g).comp (aeval f) = AlgHom.id K (MvPolynomial I K) := by
    ext i : 1
    change aeval g (aeval f (X i)) = X i
    rw [aeval_X,show f i = C (c i) * X i from rfl,map_mul,aeval_C,aeval_X]
    change C (c i) * (C ((c i)⁻¹) * X i) = X i
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ (hc i),map_one,one_mul]
  rw [algebraicIndependent_iff_injective_aeval,← e]
  exact (algebraicIndependent_iff_injective_aeval.mp h).comp
    (Function.LeftInverse.injective (show Function.LeftInverse (aeval g) (aeval f) from
      fun p => DFunLike.congr_fun ef p))

end

open MeasureTheory Real Set

theorem coefficients (s : Index) :
    ∃ b : A, b ≠ 0 ∧ ∀ w : Plane,
      (evenPart s : ℂ) * w 0 + (oddPart s : ℂ) * w 1 = (b:ℂ) * w (side s) := by
  refine ⟨evenPart s + oddPart s,?_,?_⟩
  · fin_cases s <;> norm_num [evenPart,oddPart]
  · intro w
    fin_cases s <;> simp [evenPart,oddPart,side]

theorem brown.scaled {x : Plane} (h : brown x) (s : Index) :
    ∃ c : A, c ≠ 0 ∧ (π:ℂ)^(10-s.val) * critical s = (c:ℂ) * x (side s) := by
  obtain ⟨j,w,hj,hx,hb⟩ := h
  obtain ⟨b,hb0,he⟩ := coefficients s
  have hn : j ≠ 0 := by
    intro e
    rw [e,IntermediateField.coe_zero] at hj
    exact Complex.I_ne_zero hj.symm
  let a : A := 2^(s.val+1) / (s.val.factorial : A)
  let k : A := j^(10-s.val) * (Nat.choose 10 s.val:A)
  let r : A := (2*j)^11
  have hk : k ≠ 0 := by
    have : 0 < Nat.choose 10 s.val := Nat.choose_pos (by omega)
    unfold k
    exact mul_ne_zero (pow_ne_zero _ hn) (by exact_mod_cast this.ne')
  have hr : r ≠ 0 := pow_ne_zero _ (mul_ne_zero two_ne_zero hn)
  have ha : a ≠ 0 := by
    exact div_ne_zero (pow_ne_zero _ two_ne_zero) (by exact_mod_cast (Nat.factorial_pos s.val).ne')
  refine ⟨a*b/(k*r),div_ne_zero (mul_ne_zero ha hb0) (mul_ne_zero hk hr),?_⟩
  have ep : (k:ℂ) * completed s = (b:ℂ) * w (side s) := by
    simpa [k,he] using hb s
  have ht : ((2:A):ℂ) = 2 := rfl
  have ax : x (side s) = (r:ℂ) * (π:ℂ)^11 * w (side s) := by
    rw [hx]
    simp only [r,IntermediateField.coe_pow,IntermediateField.coe_mul,ht,
      mul_pow]
    ring
  have eq : (π:ℂ)^(10-s.val) * critical s = (a:ℂ) * (π:ℂ)^11 * completed s := by
    have add : 10-s.val+(s.val+1) = 11 := by omega
    have e : (a:ℂ) = (2:ℂ)^(s.val+1) / (s.val.factorial:ℂ) := by simp [a,ht]
    have u := congrArg (fun n : ℕ => (π:ℂ)^n) add
    simp only [pow_add] at u
    rw [e,critical,← u]
    ring
  have nk : (k:ℂ) ≠ 0 := by exact_mod_cast hk
  have nr : (r:ℂ) ≠ 0 := by exact_mod_cast hr
  rw [eq,ax,show ((a*b/(k*r):A):ℂ) = (a:ℂ)*(b:ℂ)/((k:ℂ)*(r:ℂ)) from rfl]
  rw [div_mul_eq_mul_div,eq_div_iff (mul_ne_zero nk nr)]
  linear_combination (π:ℂ)^11 * (a:ℂ) * (r:ℂ) * ep

end Integrands
