module

public import OnoSums.Graph

@[expose] public section
noncomputable section
namespace OnoSums

open Matrix.GeneralLinearGroup

abbrev GLtwo := Matrix.GeneralLinearGroup (Fin 2) ℂ

theorem scalar_injective : Function.Injective (scalar (Fin 2) : ℂˣ →* GLtwo) := by
  intro x y he
  apply Units.ext
  exact Matrix.scalar_inj.mp (congrArg Units.val he)

variable {Δ : Type} [Group Δ]

theorem character_of_scalar (ρ σ : Δ →* GLtwo)
    (h : ∀ d, ∃ c : ℂˣ, ρ d = scalar (Fin 2) c * σ d) :
    ∃ χ : Δ →* ℂˣ, ∀ d, ρ d = scalar (Fin 2) (χ d) * σ d := by
  choose c hc using h
  have h₁ : c 1 = 1 := by
    apply scalar_injective
    simpa using (hc 1).symm
  have hm (d e : Δ) : c (d*e) = c d * c e := by
    apply scalar_injective
    apply mul_right_cancel (b := σ (d*e))
    rw [← hc,map_mul,map_mul,map_mul,hc d,hc e,← mul_assoc,← mul_assoc,
      mul_assoc _ (σ d),← scalar_commute,mul_assoc]
    group
  exact ⟨⟨⟨c,h₁⟩,hm⟩,hc⟩

theorem quadratic_traces (ρ σ : Δ →* GLtwo) (v : GLtwo)
    (hd : ∀ d, det (ρ d) = det (σ d))
    (h : ∀ d, ∃ c : ℂˣ, ρ d = scalar (Fin 2) c * (v * σ d * v⁻¹)) :
    ∃ χ : Δ →* ℂˣ, (∀ d, χ d ^ 2 = 1) ∧
      (∀ d, ρ d = scalar (Fin 2) (χ d) * (v * σ d * v⁻¹)) ∧
      ∀ d, (ρ d).val.trace = (χ d : ℂ) * (σ d).val.trace := by
  obtain ⟨χ,hχ⟩ := character_of_scalar ρ ((MulAut.conj v).toMonoidHom.comp σ) h
  have he (d : Δ) : ρ d = scalar (Fin 2) (χ d) * (v * σ d * v⁻¹) := hχ d
  refine ⟨χ,fun d => ?_,he,fun d => ?_⟩
  · have hdet := hd d
    rw [he,map_mul,det_scalar,Fintype.card_fin,map_mul,map_mul,map_inv,
      mul_right_comm (det v),mul_inv_cancel,one_mul] at hdet
    exact mul_right_cancel (hdet.trans (one_mul _).symm)
  · rw [he,Units.val_mul,Units.val_mul,Units.val_mul,coe_scalar,Matrix.scalar_apply,
      ← Matrix.smul_eq_diagonal_mul,Matrix.trace_smul,Matrix.trace_units_conj]
    rfl

end OnoSums
