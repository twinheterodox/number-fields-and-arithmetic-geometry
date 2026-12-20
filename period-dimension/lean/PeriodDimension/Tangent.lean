module

public import PeriodDimension.Translate

@[expose] public section
noncomputable section
namespace PeriodDimension

abbrev Square (m : ℕ) := Matrix (Fin m) (Fin m) ℂ

def E : Square 2 := !![0,1;0,0]
def F : Square 2 := !![0,0;1,0]
def bracket {n : ℕ} (x y : Square n) := x*y - y*x

/-- Simultaneous infinitesimal action on the selected plane, the low-weight
blocks, the path blocks and the previously chosen blocks, respectively. -/
structure Tangent (m p r : ℕ) where
  lie : Submodule ℂ (Square 2 × Square m × Square p × Square r)
  comm : ∀ {a b c d u v w z}, (a,b,c,d) ∈ lie → (u,v,w,z) ∈ lie →
    (bracket a u, bracket b v, bracket c w, bracket d z) ∈ lie

variable {m p r : ℕ}

@[simp] theorem bracket_zero {n : ℕ} (x : Square n) : bracket x 0 = 0 := by
  simp [bracket]

@[simp] theorem zero_bracket {n : ℕ} (x : Square n) : bracket 0 x = 0 := by
  simp [bracket]

theorem double_E (a : Square 2) :
    bracket E (bracket E a) = (-2 * a 1 0) • E := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [bracket,Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply] <;> simp [E]
  ring

theorem double_F (a : Square 2) :
    bracket F (bracket F a) = (-2 * a 0 1) • F := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [bracket,Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply] <;> simp [F]
  ring

theorem diagonal_E (a : Square 2) (h : a 1 0 = 0) :
    bracket a E = (a 0 0 - a 1 1) • E := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [bracket,Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply] <;> simp [E,h]

namespace Tangent

variable {T : Tangent m p r}

def projects (T : Tangent m p r) (X : Square 2) : Prop :=
  ∃ b c d, (X,b,c,d) ∈ T.lie

def supported (T : Tangent m p r) (X : Square 2) : Prop :=
  ∃ b c, (X,b,c,0) ∈ T.lie

def separate (T : Tangent m p r) : Prop :=
  ∃ X, T.supported X ∧ (X 0 0 ≠ X 1 1 ∨ X 0 1 ≠ 0 ∨ X 1 0 ≠ 0)

theorem isolate {X : Square 2} (h : T.projects E) (k : T.supported X)
    (hX : X 1 0 ≠ 0) : T.supported E := by
  obtain ⟨b,c,d,h⟩ := h
  obtain ⟨v,w,k⟩ := k
  have l := T.comm h (T.comm h k)
  rw [double_E, bracket_zero, bracket_zero] at l
  have hn : -2 * X 1 0 ≠ 0 := mul_ne_zero (by norm_num) hX
  have t := T.lie.smul_mem (-2 * X 1 0)⁻¹ l
  simp only [Prod.smul_mk,smul_zero, inv_smul_smul₀ hn] at t
  exact ⟨_,_,t⟩

theorem first_root (h : T.projects E) (k : T.projects F) (hs : T.separate) :
    T.supported E := by
  obtain ⟨X,hX,hn⟩ := hs
  by_cases h10 : X 1 0 = 0
  · obtain ⟨v,w,hv⟩ := hX
    rcases hn with ha|hb|hc
    · obtain ⟨b,c,d,h⟩ := h
      have l := T.comm hv h
      rw [diagonal_E X h10, zero_bracket] at l
      have t := T.lie.smul_mem (X 0 0 - X 1 1)⁻¹ l
      simp only [Prod.smul_mk,smul_zero,inv_smul_smul₀ (sub_ne_zero.mpr ha)] at t
      exact ⟨_,_,t⟩
    · obtain ⟨b,c,d,hf⟩ := k
      have l := T.comm hf (T.comm hf hv)
      rw [double_F, bracket_zero, bracket_zero] at l
      apply isolate (X := (-2 * X 0 1) • F) h ⟨_,_,l⟩
      simp [F,hb]
    · exact (hc h10).elim
  · exact isolate h hX h10

end Tangent
end PeriodDimension
