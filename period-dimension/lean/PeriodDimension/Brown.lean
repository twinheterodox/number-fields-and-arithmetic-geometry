module

public import PeriodDimension.Scaling

@[expose] public section
noncomputable section
namespace PeriodDimension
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

end PeriodDimension
