module

public import MockCoefficients.ThetaRegular
public import MockCoefficients.PeriodProducts
public import MockCoefficients.DepletedPeriods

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

open UpperHalfPlane Filter Arithmetic Coordinates

theorem gamma_dvd {a b : ℕ} (h : a ∣ b) : Gamma b ≤ Gamma a := by
  intro g hg
  rw [CongruenceSubgroup.Gamma_mem] at hg ⊢
  obtain ⟨ha,hb,hc,hd⟩ := hg
  let φ := ZMod.castHom h (ZMod a)
  exact ⟨by simpa using congrArg φ ha,by simpa using congrArg φ hb,
    by simpa using congrArg φ hc,by simpa using congrArg φ hd⟩

def parameterPowers (m : ℕ) (i : Fin m) (z : ℍ) := thetaCoord z ^ i.val

theorem parameters_fixed (m : ℕ) (i : Fin m) (g : Change) (hg : g ∈ Gamma 4) (z : ℍ) :
    parameterPowers m i (g • z) = parameterPowers m i z := by
  have he := weight_zero_value (coord_invariant _ hg) z
  rw [mob_eq] at he
  rw [parameterPowers,parameterPowers,he]

theorem concrete_products {ι : Type} [Fintype ι] {w d : ℕ} {F G : ℂ → ℂ}
    (h : Maass M r F G) (c : CuspData w d F G) (hg : restrictH G ≠ 0) :
    ∀ᶠ q : ℕ in atTop, ∃ H,
      FourierAt w d H (inverseBolCoeff w d 0 (deplete d q (multiplied w d r F G))) ∧
      ∀ (a b j : ι → ℕ), Injective (fun i => (a i,b i,j i)) → ∀ m : ℕ,
      LinearIndependent ℂ (terms (periods thetaSquare thetaCoord) H a b j (parameterPowers m)) := by
  filter_upwards [depleted_independent h c hg,eventually_gt_atTop 0] with q he hq
  obtain ⟨H,hH,hind⟩ := he
  let N := 4 * (M*q^2)
  have : NeZero N := ⟨(mul_pos (by decide : 0 < 4) (mul_pos h.level (pow_pos hq _))).ne'⟩
  have h₄ : Gamma N ≤ Gamma 4 := gamma_dvd (dvd_mul_right _ _)
  have hm : Gamma N ≤ Gamma (M*q^2) := gamma_dvd (dvd_mul_left _ _)
  refine ⟨H,hH,fun a b j hi m => ?_⟩
  exact terms_independent (Γ := Gamma N) (U := regularPoints) hi
    (fun i g hγ => parameters_fixed m i g (h₄ hγ)) (independent_parameters coord_infinite m)
    (fun z hz => hind N _ le_rfl hm _ z (theta_frame h₄ hz.1 hz.2))

end Monodromy
end MockCoefficients
