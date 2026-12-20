module

public import OnoSums.CuspExpansions

@[expose] public section
noncomputable section
namespace OnoSums

theorem line_preserved {F : Frame} {R : Paired} {g : Mat 2}
    {z : ℂ} (hp : Scaled z F.p) (hq : Scaled z F.q)
    (hr : Preserves R) (h : paired R F.period (F.acted g)) : g 1 0 = 0 := by
  obtain ⟨u,hu⟩ := hp
  obtain ⟨v,hv⟩ := hq
  have he : (v:ℂ)*F.p = (u:ℂ)*F.q := by rw [hu,hv]; ring
  have h₁ : (F.p,F.p * (g 0 0 + g 1 0)) ∈ R := by
    simpa [Frame.period, Frame.acted,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,mul_add] using h 0 0
  have h₂ : (F.q,F.q * (g 0 0 - g 1 0)) ∈ R := by
    simpa [Frame.period, Frame.acted,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,mul_add,sub_eq_add_neg]
      using h 1 0
  have ht : (v:ℂ)*(F.p * (g 0 0 + g 1 0)) - (u:ℂ)*(F.q * (g 0 0 - g 1 0)) = 0 :=
    hr _ (R.sub_mem (R.mul_mem (R.algebraMap_mem v) h₁)
      (R.mul_mem (R.algebraMap_mem u) h₂)) (sub_eq_zero.mpr he)
  have hv' : (v:ℂ) ≠ 0 := fun l => F.hq (by rw [hv,l,zero_mul])
  rw [← mul_assoc,← mul_assoc,← he] at ht
  apply mul_left_cancel₀ (mul_ne_zero hv' F.hp)
  linear_combination ht / 2

variable {Γ U H : Type} {M : Γ → U ⊕ H → Mat 2}
    {F : U ⊕ H → Frame}

theorem cm_axes (ho : periodOrbit F (Set.range M))
    (hc : ∀ k, ∃ l Ω, (F (.inr k)).CMData Ω l)
    (hn : ∀ g k, ∃ g', M g' (.inr k) 1 0 = M g (.inr k) 0 1) (k : H) (g : Γ) :
    M g (.inr k) 0 1 = 0 ∧ M g (.inr k) 1 0 = 0 := by
  obtain ⟨l,Ω,hd⟩ := hc k
  obtain ⟨r,P,_,hp,hq⟩ := hd.cocycle
  have he (g : Γ) : M g (.inr k) 1 0 = 0 := by
    obtain ⟨R,hr,hm⟩ := ho _ ⟨g,rfl⟩
    exact line_preserved (P.column hd.nonzero hp) (P.column hd.nonzero hq) hr (hm _)
  obtain ⟨g',h⟩ := hn g k
  exact ⟨h.symm.trans (he g'),he g⟩

end OnoSums
