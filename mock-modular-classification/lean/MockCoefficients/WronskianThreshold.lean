module

public import MockCoefficients.WronskianCut

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Arcs Jet UpperHalfPlane
open scoped Matrix MatrixGroups Modular ModularForm
variable {w : ℕ}

theorem threshold (hw : 0 < w) (e N s A : ℕ) (B : ℝ)
    (hn : w*N ≤ A) :
    ∃ H : ℕ, ∀ L X : ℕ, H+A*L ≤ X →
      (N:ℝ)*(((6*s+2*L:ℕ):ℝ)+2*N)+1 ≤
        12 * (((X:ℝ)-e)/(2*w)-N*B) := by
  obtain ⟨H,hH⟩ := exists_nat_gt ((e:ℝ)+2*w*(N*B+N*(6*s+2*N)+1))
  refine ⟨H,fun L X hX => ?_⟩
  have h₁ : (H:ℝ) + (w:ℝ)*N*L ≤ X := by
    exact_mod_cast (Nat.add_le_add_left (Nat.mul_le_mul_right L hn) H).trans hX
  push_cast
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  rw [← div_le_iff₀' (by norm_num : (0:ℝ) < 12),le_sub_iff_add_le,le_div_iff₀ (by positivity)]
  linarith [show (0:ℝ) ≤ (w:ℝ)*N*(6*s+2*N) by positivity,
    show (0:ℝ) ≤ (w:ℝ)*N*L by positivity]

end Wronskian
end MockCoefficients
