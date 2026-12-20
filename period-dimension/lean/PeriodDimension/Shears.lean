module

public import PeriodDimension.Paths

@[expose] public section
noncomputable section
namespace PeriodDimension

def stable (B : Set Plane) (M : Square 2) : Prop :=
  ∀ x ∈ B, ∀ t : ℂ, x + t • M.mulVec x ∈ B

theorem E_nil : E * E = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two] <;> simp [E]

theorem F_nil : F * F = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two] <;> simp [F]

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

end PeriodDimension
