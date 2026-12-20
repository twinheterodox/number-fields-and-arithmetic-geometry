module

public import OnoSums.Individual

@[expose] public section
noncomputable section
namespace OnoSums

/-- Coordinates of a single-valued involution on the holomorphic vector. -/
def imageU (t b : ℂ) : ℂ × ℂ := (b / t, 1 / t)

def twistMap (c d : A) (x : ℂ × ℂ) : ℂ × ℂ :=
  (x.1 + c * x.2, d * x.2)

theorem twist_parameters {t b t' b' : ℂ} {c d e : A}
    (ht : t ≠ 0) (ht' : t' ≠ 0) (he : e ≠ 0)
    (h : twistMap c d (imageU t b) = (e : ℂ) • imageU t' b') :
    d ≠ 0 ∧ t' = ((e/d : A) : ℂ) * t ∧
      b' = ((c/d : A) : ℂ) + ((1/d : A) : ℂ) * b := by
  have h₁ : b / t + (c : ℂ) * (1 / t) = (e : ℂ) * (b' / t') := congrArg Prod.fst h
  have h₂ : (d : ℂ) * (1 / t) = (e : ℂ) * (1 / t') := congrArg Prod.snd h
  have he' : (e : ℂ) ≠ 0 := fun h => he (Subtype.ext h)
  have hd : (d : ℂ) ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at h₂
    exact mul_ne_zero he' (one_div_ne_zero ht') h₂.symm
  refine ⟨fun hz => hd (by rw [hz]; rfl),?_,?_⟩
  · change t' = (e : ℂ) / (d : ℂ) * t
    field_simp at h₂ ⊢
    linear_combination h₂
  · change b' = (c : ℂ) / (d : ℂ) + (1 : ℂ) / (d : ℂ) * b
    have h₃ : b + (c : ℂ) = (d : ℂ) * b' := by
      field_simp at h₁ h₂
      apply mul_right_cancel₀ ht'
      linear_combination h₁ - b' * h₂
    field_simp
    linear_combination -h₃

theorem self_twist {t b : ℂ} {c d : A} (ht : t ≠ 0)
    (h : twistMap c d (imageU t b) = (-1 : ℂ) • imageU t b) :
    d = -1 ∧ b = ((-c / 2 : A) : ℂ) := by
  have h₁ : b / t + (c : ℂ) * (1 / t) = (-1 : ℂ) * (b / t) := congrArg Prod.fst h
  have h₂ : (d : ℂ) * (1 / t) = (-1 : ℂ) * (1 / t) := congrArg Prod.snd h
  refine ⟨Subtype.ext (mul_right_cancel₀ (one_div_ne_zero ht) h₂),?_⟩
  change b = -(c : ℂ) / ((2 : A) : ℂ)
  rw [show ((2 : A) : ℂ) = 2 by exact map_ofNat (algebraMap A ℂ) 2]
  field_simp at h₁ ⊢
  linear_combination h₁

end OnoSums
