module

public import MockCoefficients.WronskianPrimitive
public import MockCoefficients.TaylorIndependent

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Arcs Jet Arithmetic Minors Monodromy Coordinates Projection UpperHalfPlane CongruenceSubgroup Filter
open scoped Matrix MatrixGroups Modular ModularForm Topology

variable {r M w d q : ℕ} {F G H : ℂ → ℂ} {a : ℕ → ℂ}

theorem recover_primitive (h : FourierAt w d F a) (h0 : a d = 0)
    (he : FourierAt w d H (inverseBolCoeff w d 0 a)) :
    scalarPrimitive (Jet.scale • F) H := by
  obtain ⟨U,hU,hp⟩ := first_primitive h h0
  intro z hz
  apply (hp z hz).congr_of_eventuallyEq
  filter_upwards [upper_open.mem_nhds hz] with u hu
  exact mul_left_cancel₀ (pow_ne_zero _ (Periodic.qParam_ne_zero _))
    ((he.sum u hu).unique (hU.sum u hu))

theorem maass_moved [NeZero M] (h : Maass M r F G) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ g : Change, OnStrips (-B) (fun z => bol r F (g • z : ℍ)) := by
  apply moved_cusps h.bol_invariant
  intro g
  obtain ⟨d,he,_⟩ := (h.weak g).2
  exact ⟨_,d,he⟩

theorem depleted_bounds {K : Type} [Field K] (σ : K →+* ℂ) (h : Maass M r F G)
    (c : CuspData w d F G) (hq : 0 < q)
    (he : FourierAt w d H (inverseBolCoeff w d 0 (deplete d q (multiplied w d r F G)))) :
    WindowGrowth σ r H ∧ ∃ D, Tracked (Gamma (4*(M*q^2))) r D H := by
  have hm := depleted_form h w hq
  have hs := depleted_series h.toWithShadow c hq
  have hp := recover_primitive hs (by unfold deplete; exact ite_eq_left (show d ≡ d [MOD q] from rfl)) he
  have : NeZero (M*q^2) := ⟨hm.level.ne'⟩
  obtain ⟨B,hb,hg⟩ := maass_moved hm
  refine ⟨window_growth σ r (by positivity : 0 ≤ B+1) (primitive_growth hp hb hg),?_⟩
  have hl : Gamma (4*(M*q^2)) ≤ Gamma (M*q^2) := gamma_dvd (dvd_mul_left _ _)
  exact primitive_profile (fun g hg' => hm.bol_invariant g (hl hg')) (fun _ hz => hs.holo hz) hp

end Wronskian
end MockCoefficients
