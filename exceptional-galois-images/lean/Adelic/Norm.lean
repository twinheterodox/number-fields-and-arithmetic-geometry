module

public import Adelic.Local
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
noncomputable section
namespace Adelic
open NumberField Finset
open scoped NumberField

variable {E k : Type} [Field E] [NumberField E] [IsGalois ℚ E] [Field k]
variable {q d ℓ : ℕ} [CharP k ℓ]

theorem norm_detect (ι : E →+* ℂ) (r : 𝓞 E →+* k) (x : 𝓞 E)
    (h : ∀ σ : E ≃ₐ[ℚ] E, ‖ι (σ x)‖ ≤ (q : ℝ)^d)
    (hl : q^(d * Module.finrank ℚ E) < ℓ) (hr : r x = 0) : x = 0 := by
  classical
  by_contra hx
  let z := Rat.ringOfIntegersEquiv (NumberField.RingOfIntegers.norm ℚ x)
  have hz : (z : 𝓞 ℚ) = NumberField.RingOfIntegers.norm ℚ x := by
    apply Rat.ringOfIntegersEquiv.injective
    rw [map_intCast,Int.cast_id]
  have hd : x ∣ (z : 𝓞 E) := by
    simpa only [← hz,map_intCast] using NumberField.RingOfIntegers.dvd_norm ℚ x
  have hdiv : ℓ ∣ z.natAbs := by
    apply Int.natCast_dvd.mp
    apply (CharP.intCast_eq_zero_iff k ℓ z).mp
    obtain ⟨y,hy⟩ := hd
    rw [← map_intCast r,hy,map_mul,hr,zero_mul]
  have hz' : (z:E) = ∏ σ : E ≃ₐ[ℚ] E, σ x := by
    have hh := NumberField.RingOfIntegers.coe_algebraMap_norm ℚ x
    rw [Algebra.norm_eq_prod_automorphisms,← hz,map_intCast,
      NumberField.RingOfIntegers.coe_eq_algebraMap,map_intCast] at hh
    exact hh
  have hn : z ≠ 0 := by
    intro H
    have hne : (z:E) ≠ 0 := by
      rw [hz']
      exact prod_ne_zero_iff.mpr fun σ _ => (map_ne_zero_iff σ σ.injective).mpr
        (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hx)
    exact hne (by rw [H,Int.cast_zero])
  have hle : (z.natAbs:ℝ) ≤ (q:ℝ)^(d*Module.finrank ℚ E) := by
    have ha := congrArg (fun y => ‖ι y‖) hz'
    rw [map_intCast,map_prod,Complex.norm_intCast,norm_prod] at ha
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,ha]
    refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => h i)).trans ?_
    rw [prod_const,card_univ,← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank,pow_mul]
  have hle' : z.natAbs ≤ q^(d*Module.finrank ℚ E) := by exact_mod_cast hle
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hdiv).not_gt (hle'.trans_lt hl)

theorem same_of_reduce (ι : E →+* ℂ) (r : 𝓞 E →+* k) {x y : 𝓞 E}
    (hq : 2 ≤ q) (hl : q^((d+1) * Module.finrank ℚ E) < ℓ)
    (h : ∀ σ : E ≃ₐ[ℚ] E, ‖ι (σ x)‖ ≤ (q : ℝ)^d)
    (h' : ∀ σ : E ≃ₐ[ℚ] E, ‖ι (σ y)‖ ≤ (q : ℝ)^d) (hr : r x = r y) : x = y := by
  apply sub_eq_zero.mp
  refine norm_detect ι r _ ?_ hl (by rw [map_sub,hr,sub_self])
  intro σ
  rw [NumberField.RingOfIntegers.coe_eq_algebraMap,map_sub,map_sub,map_sub,pow_succ]
  refine (norm_sub_le _ _).trans ((add_le_add (h σ) (h' σ)).trans ?_)
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hq) (by positivity)

end Adelic
