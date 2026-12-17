module

public import MockCoefficients.FrameClass
public import MockCoefficients.WronskianDepleted

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Arcs Jet Monodromy Wronskian Minors UpperHalfPlane Arithmetic Coordinates CongruenceSubgroup
open scoped Matrix MatrixGroups Modular ModularForm
variable {K : Type} [Field K] {w M d r : ℕ} {F G : ℂ → ℂ}

theorem primitive_start (h : Maass M r F G) (c : CuspData w d F G) :
    ∃ H, FourierAt w d H (inverseBolCoeff w d 0 (multiplied w d r F G)) ∧
      scalarPrimitive (Jet.scale • bol r F) H := by
  have he : FourierAt w d (bol r F) (multiplied w d r F G) := by
    unfold multiplied
    simpa only [Complex.ofReal_natCast] using c.bol_series h.toWithShadow
  exact first_primitive he (by simp [multiplied])

theorem represents_scaled {H : ℂ → ℂ} {f : PowerSeries K} {σ : K →+* ℂ}
    (h : FourierAt w d H (fun n => σ (PowerSeries.coeff n f))) (D : ℕ) :
    Represents w (2*d) (scaled σ D f) (restrictH (fun z => (D:ℂ)*H z)) := by
  have he : Represents w (2*d) (PowerSeries.map σ (PowerSeries.expand 2 (NeZero.ne 2) f))
      (restrictH H) := by
    intro z
    simp only [PowerSeries.coeff_map,RingHom.id_apply,pow_mul (commonParam w z),common_width,
      restrictH]
    exact expand_primitive h z
  exact he.scale D

theorem bol_growth (h : Maass M r F G) (c : CuspData w d F G) :
    ∃ b, Scalar (Gamma M) (r+2) b (bol r F) := by
  have : NeZero M := ⟨h.level.ne'⟩
  obtain ⟨B,_,hg⟩ := maass_moved h
  obtain ⟨b,hb⟩ := exists_nat_gt B
  have he := c.bol_series h.toWithShadow
  refine ⟨b,scalar_of ⟨holo_analytic (fun _ hz => he.holo hz),?_⟩ h.bol_invariant⟩
  exact fun p t ht => (hg p).weaken (neg_le_neg (hb.trans ht).le)

theorem scaled_class {σ : K →+* ℂ} {f : PowerSeries K}
    (h : Maass M r F G) (c : CuspData w d F G)
    (hf : ∀ n, σ (PowerSeries.coeff n f) = inverseBolCoeff w d 0 (multiplied w d r F G) n)
    {Γ : Subgroup Change} (hΓ : Γ ≤ Gamma M) :
    ∃ b, ∀ D, Class Γ w (2*d) (r+2) b 0 (shifted (2*d) (scaled σ D f)) := by
  obtain ⟨b,hb⟩ := bol_growth h c
  obtain ⟨H,hH,hp⟩ := primitive_start h c
  rw [← funext hf] at hH
  have hw : 0 < w := by exact_mod_cast c.width
  refine ⟨b,fun D => ?_⟩
  have he := (represents_scaled hH D).shifted hw
  have heq : restrictH (delta w (fun z => (D:ℂ)*H z)) =
      restrictH (fun z => slope w * ((D:ℂ)*(Jet.scale*bol r F z))) := by
    funext z
    rw [restrictH,restrictH,delta,((hp _ z.im_pos).const_mul (D:ℂ)).deriv]
    rfl
  rw [heq] at he
  exact Class.of_scalar ((((hb.narrow hΓ).scale Jet.scale).scale D).scale (slope w)) he

end FrameSpan
end MockCoefficients
