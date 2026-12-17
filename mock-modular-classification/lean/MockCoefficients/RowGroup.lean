module

public import MockCoefficients.RowHomogeneous
public import MockCoefficients.RowCorrection
public import MockCoefficients.TensorProductLaw

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Monodromy
open Polynomial Finset Function
open scoped Classical

open Arcs Jet CongruenceSubgroup
open OAI.NumberTheory.Transcendence.MumfordTate.CForms
open scoped Matrix MatrixGroups Modular ModularForm

variable {M r : ℕ} {Γ : Subgroup Change} {A : Change → TensorIndex r → ℂ}

def act (g : Change) (v : Row) : Row :=
  (v.1 * g 0 0 + v.2 * g 1 0,v.1 * g 0 1 + v.2 * g 1 1)

def bottom (g : Change) : Row := (g 1 0,g 1 1)

theorem bottom_mul (g h : Change) : bottom (g*h) = act h (bottom g) := by
  simp [bottom,act,Matrix.mul_apply,Fin.sum_univ_two]

theorem act_mul (g h : Change) (v : Row) : act (g*h) v = act h (act g v) := by
  ext <;> simp [act,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem act_surjective (g : Change) : Surjective (act g) := by
  intro v
  exact ⟨act g⁻¹ v,by rw [← act_mul,inv_mul_cancel]; simp [act]⟩

theorem act_ray (g : Change) (v : Row) (t : ℂ) : act g (ray t v) = ray t (act g v) := by
  ext <;> simp only [act,ray] <;> ring

def samples (M k : ℕ) : ℂ := (M:ℂ) * k

theorem distinct_samples (M : ℕ) [NeZero M] : Injective (samples M) := by
  intro k l he
  exact Nat.cast_injective (R := ℂ) (mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne M)) he)

theorem up_det (n : ℤ) : (!![1,n;0,1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
  simp [Matrix.det_fin_two]

theorem down_det (n : ℤ) : (!![1,0;n,1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
  simp [Matrix.det_fin_two]

def up (M k : ℕ) : Change := ⟨!![1,(M:ℤ)*k;0,1],up_det _⟩
def down (M k : ℕ) : Change := ⟨!![1,0;(M:ℤ)*k,1],down_det _⟩

theorem up_mem (M k : ℕ) : up M k ∈ Gamma M := by
  rw [CongruenceSubgroup.Gamma_mem]
  simp [up]

theorem down_mem (M k : ℕ) : down M k ∈ Gamma M := by
  rw [CongruenceSubgroup.Gamma_mem]
  simp [down]

theorem act_up (M k : ℕ) : act (up M k) = fun v => (v.1,v.2+samples M k*v.1) := by
  funext v
  simp [act,up,samples,add_comm,mul_comm]

theorem act_down (M k : ℕ) : act (down M k) = fun v => (v.1+samples M k*v.2,v.2) := by
  funext v
  simp [act,down,samples,mul_comm]

end Monodromy
end MockCoefficients
