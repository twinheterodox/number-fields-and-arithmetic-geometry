module

public import PeriodDimension.Tangent

@[expose] public section
noncomputable section
namespace PeriodDimension
namespace Tangent

variable {m p r : ℕ} {T : Tangent m p r}

def weightData (T : Tangent m p r) (d : ℕ) : Prop :=
  ∃ (w : Fin m → ℕ) (c : Square p) (z : Square r),
    (∀ i, w i ≤ d) ∧
    (Matrix.diagonal ![((d+1:ℕ) : ℂ),0], Matrix.diagonal (fun i => (w i : ℂ)), c, z) ∈ T.lie

theorem root_weight (D : ℂ) : bracket (Matrix.diagonal ![D,0]) E = D • E := by
  ext i j
  rw [bracket,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.smul_apply]
  fin_cases i <;> fin_cases j <;> simp [E]

/-- Intersect the kernel of the earlier blocks with every low-weight
matrix-entry kernel. Each step is a linear combination with a Lie bracket. -/
theorem kill_low {d : ℕ} (ht : T.weightData d) (hs : T.supported E)
    (s : Finset (Fin m × Fin m)) :
    ∃ b c, (E,b,c,0) ∈ T.lie ∧ ∀ ij ∈ s, b ij.1 ij.2 = 0 := by
  obtain ⟨w,c,z,hw,ht⟩ := ht
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨b,x,h⟩ := hs
    exact ⟨b,x,h,by simp⟩
  | @insert ij s _ ih =>
    obtain ⟨b,x,hb,hx⟩ := ih
    let q := (w ij.1 : ℂ) - (w ij.2 : ℂ)
    let t := ((d+1 : ℕ) : ℂ) - q
    have ht0 : t ≠ 0 := by
      apply sub_ne_zero.mpr
      intro e
      have h := (eq_sub_iff_add_eq.mp e)
      have : d + 1 + w ij.2 = w ij.1 := by exact_mod_cast h
      have := hw ij.1
      omega
    have hu := T.lie.smul_mem t⁻¹ (T.lie.sub_mem (T.comm ht hb) (T.lie.smul_mem q hb))
    simp only [Prod.smul_mk, Prod.mk_sub_mk, bracket_zero, smul_zero, sub_zero,
      root_weight, ← sub_smul] at hu
    rw [inv_smul_smul₀ ht0] at hu
    refine ⟨_,_,hu,?_⟩
    intro kl hkl
    rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply, bracket,
      Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
    rcases Finset.mem_insert.mp hkl with rfl|h
    · simp only [q,smul_eq_mul]
      ring
    · simp [hx _ h]

theorem root_low {d : ℕ} (hw : T.weightData d) (hs : T.supported E) :
    ∃ c, (E,0,c,0) ∈ T.lie := by
  obtain ⟨b,c,h,hb⟩ := kill_low hw hs Finset.univ
  have eq : b = 0 := Matrix.ext fun i j => hb (i,j) (Finset.mem_univ _)
  exact ⟨c,eq ▸ h⟩

end Tangent
end PeriodDimension
