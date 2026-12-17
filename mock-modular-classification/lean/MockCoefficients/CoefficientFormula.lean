module

public import MockCoefficients.CorrectionFormula
public import MockCoefficients.Classes

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Arithmetic

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open UpperHalfPlane ModularForm CongruenceSubgroup MatrixGroups LaurentSeries
open scoped Classical ModularForm Modular Manifold
open Arcs
variable {N : ℕ} [NeZero N] {k : ℤ} {f g : ℍ → ℂ}


open Jet Coordinates Function
variable {r d : ℕ} {F G : ℂ → ℂ} {ι J : Type}

def cuspRows (N r : ℕ) : CuspSpace N r →ₗ[ℂ] (ℕ → ℂ) :=
  LinearMap.pi (fun n : ℕ => Modular.qLinear one_pos (Modular.one_period N) (n+1))

theorem cusp_row (u : CuspSpace N r) (n : ℕ) :
    rows 1 (u : ℍ → ℂ) (n+1) = cuspRows N r u n := by
  rw [rows,(has_gamma1 u).eq,← Nat.cast_one (R := ℤ),← Nat.cast_add,coeff_coe_powerSeries]
  rfl

omit [NeZero N] in
theorem cusp_rows_injective (N r : ℕ) : Injective (cuspRows N r) := by
  intro u s h
  apply Modular.q_ext one_pos (Modular.one_period N)
  intro m
  cases m with
  | zero =>
    rw [CuspFormClass.qExpansion_coeff_zero u one_pos (Modular.one_period N),
      CuspFormClass.qExpansion_coeff_zero s one_pos (Modular.one_period N)]
  | succ n => exact congrFun h n

omit [NeZero N] in
theorem cusp_rows_independent {u : ι → CuspSpace N r} (hu : LinearIndependent ℂ u) :
    LinearIndependent ℂ (fun i => cuspRows N r (u i)) :=
  hu.map' _ (LinearMap.ker_eq_bot.mpr (cusp_rows_injective N r))

variable [Fintype ι] {u s : ι → CuspSpace N r} {v : ι → Coh N r} {μ l β t : ι → ℂ}

/-- All positive rows of the harmonic Maass form, with the polar-field
lift and the eigenplane coordinates separated. -/
theorem coefficient_formula (hm : Maass N r F G)
    (hi : ∀ γ ∈ Gamma1 N, restrictH F ∣[-(r:ℤ)] γ = restrictH F)
    (c : CuspData 1 d F G) {b : ℍ → ℂ} {g : CuspSpace N r}
    (he : restrictH (bol r F) = b + (g : ℍ → ℂ))
    (hh : Essential N ((r+2:ℕ):ℤ) b)
    (h : AntiLines u s v β t)
    (hb : classAt (Gamma1 N) r b = ∑ i, (μ i • positiveClass N r (u i) + l i • v i)) :
    ∀ n : ℕ, MockCoefficients.weight r n * sequence 1 d r F G n =
      rows 1 b (n+1) + ∑ i, (l i * β i - μ i) * cuspRows N r (u i) n := by
  obtain ⟨hc,_,_⟩ := hm.correction_and_shadow hi he h hb
  intro n
  have ha := essential_bol hm hi
  have hr := (ha.one.has.sub hh.one.has).eq
  rw [show restrictH (bol r F) - b = (g : ℍ → ℂ) by rw [he,add_sub_cancel_left]] at hr
  have hrow : rows 1 (g : ℍ → ℂ) (n+1) = rows 1 (restrictH (bol r F)) (n+1) -
      rows 1 b (n+1) := by rw [rows,hr,HahnSeries.coeff_sub]; rfl
  rw [cusp_row,hc,cuspCorrection,map_sum,Finset.sum_apply] at hrow
  simp only [map_smul,Pi.smul_apply,smul_eq_mul] at hrow
  rw [hrow,add_sub_cancel,positive_rows c hm.toWithShadow,sequence,positivePart,Nat.cast_one]
  rfl

end Arithmetic
end MockCoefficients
