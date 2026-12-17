module

public import MockCoefficients.Shears
public import MockCoefficients.Delta

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Period
open IntermediateField Cardinal
variable {K E : IntermediateField ℚ ℂ} {ι : Type}

variable {x : Entries ι}

theorem hol_wedge (i : ι) (h : det i x ≠ 0) :
    wedge (hol i x) (other i x) = (det i x)⁻¹ := by
  simp only [wedge,hol,other]
  field_simp
  unfold det
  ring

theorem hol_mem (i : ι) : Delta.over (base K x) (hol i x) :=
  ⟨member_generated K (fun j => fixed j x) (some (i,false)),
   member_generated K (fun j => fixed j x) (some (i,true))⟩

theorem recover_entries (i : ι) (h : det i x ≠ 0) (hd : det i x ∈ E)
    (hw : Delta.over E (hol i x)) (hp : Delta.over E (other i x)) :
    ∀ j k : Fin 2, x (some (i,j,k)) ∈ E := by
  intro j k
  have h₁ := E.mul_mem hp.2 hd
  have h₂ := E.neg_mem (E.mul_mem hp.1 hd)
  have h₃ := E.neg_mem (E.mul_mem hw.2 hd)
  have h₄ := E.mul_mem hw.1 hd
  simp only [hol,other,div_mul_cancel₀ _ h,neg_neg] at h₁ h₂ h₃ h₄
  fin_cases j <;> fin_cases k
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄

end Period
end MockCoefficients
