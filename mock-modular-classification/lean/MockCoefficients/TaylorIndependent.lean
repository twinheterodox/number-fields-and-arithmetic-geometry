module

public import MockCoefficients.TaylorGeometry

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

open Minors Arithmetic Filter Coordinates
variable {w d : ℕ} {F G : ℂ → ℂ} {K : Type} [Field K]

def AllWindows (hw : w ≠ 0) (r d q : ℕ) (f : PowerSeries K) :=
  ∀ m L, LinearIndependent K (auxRows hw (baseIndex (r := r) (m := m))
    slopeIndex heightIndex (r*(4*m)) d (4*m) L (removed q d f))

theorem all_independent (h : Maass M r F G) (c : CuspData w d F G)
    (hg : restrictH G ≠ 0) (hw : w ≠ 0) {f : PowerSeries K} {σ : K →+* ℂ}
    (hf : ∀ n, σ (PowerSeries.coeff n f) = inverseBolCoeff w d 0 (multiplied w d r F G) n) :
    ∀ᶠ q : ℕ in atTop, AllWindows hw r d q f := by
  filter_upwards [depleted_independent h c hg,eventually_gt_atTop 0] with q he hq
  obtain ⟨H,hH,hind⟩ := he
  let N := 4 * (M*q^2)
  have : NeZero N := ⟨(mul_pos (by decide : 0 < 4) (mul_pos h.level (pow_pos hq _))).ne'⟩
  have h₄ : Gamma N ≤ Gamma 4 := gamma_dvd (dvd_mul_right _ _)
  have hm : Gamma N ≤ Gamma (M*q^2) := gamma_dvd (dvd_mul_left _ _)
  have hs : FourierAt w d H (fun n => σ (PowerSeries.coeff n (removed q d f))) := by
    rw [funext (removed_primitive σ hf q)]
    exact hH
  intro m L
  exact aux_independent hs (window_injective r m) slope_bound height_bound hw h₄
    (fun z hz => hind N _ le_rfl hm _ z (theta_frame h₄ hz.1 hz.2)) L

theorem windows_stabilize {hw : w ≠ 0} {q : ℕ} {f : PowerSeries K}
    (h : AllWindows hw r d q f) (m L : ℕ) :
    ∀ᶠ X : ℕ in atTop, LinearIndependent K
      (table X (auxRows hw (baseIndex (r := r) (m := m)) slopeIndex heightIndex
        (r*(4*m)) d (4*m) L (removed q d f))).row :=
  cut_independent (h m L)

end Monodromy
end MockCoefficients
