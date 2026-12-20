module

public import OnoSums.JointOrbit

@[expose] public section
noncomputable section
namespace OnoSums

theorem trivial_center : Subgroup.center PSLtwo = ⊥ := by
  have hc : ∃ a : ℂ, a ≠ 0 ∧ a ^ 2 ≠ 1 := ⟨2,by norm_num,by norm_num⟩
  let : IsSimpleGroup PSLtwo := Matrix.ProjectiveSpecialLinearGroup.rank_two_simple' hc
  refine (Subgroup.Normal.eq_bot_or_eq_top _).resolve_right fun h => ?_
  have he : commutator PSLtwo = ⊥ := (commutator_eq_bot_iff_center_eq_top _).mpr h
  exact top_ne_bot ((SL2Simple.PSL_commutator_eq_top hc).symm.trans he)

theorem conjugators {x y : PSLtwo} (h : ∀ z, x * z * x⁻¹ = y * z * y⁻¹) : x = y := by
  have hm : y⁻¹ * x ∈ Subgroup.center PSLtwo := by
    rw [Subgroup.mem_center_iff]
    intro z
    calc
      z * (y⁻¹ * x) = y⁻¹ * (y * z * y⁻¹) * x := by group
      _ = y⁻¹ * (x * z * x⁻¹) * x := by rw [h]
      _ = y⁻¹ * x * z := by group
  rw [trivial_center,Subgroup.mem_bot,inv_mul_eq_one] at hm
  exact hm.symm

/-- The largest Hodge–Tate weight in the trace-free adjoint representation
determines the weight of a primitive form. -/
def adjointWeights (k : ℕ) : Set ℤ := {-(k - 1 : ℤ),0,(k - 1 : ℤ)}

theorem weight_eq {k k' : ℕ} (hk : 2 ≤ k) (hk' : 2 ≤ k')
    (h : adjointWeights k = adjointWeights k') : k = k' := by
  have hm : (k - 1 : ℤ) ∈ adjointWeights k' := h ▸ (by simp [adjointWeights] :
    (k - 1 : ℤ) ∈ adjointWeights k)
  simp [adjointWeights] at hm
  omega

end OnoSums
