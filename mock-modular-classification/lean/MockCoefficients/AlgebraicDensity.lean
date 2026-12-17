module

public import MockCoefficients.PeriodDensity
public import MockCoefficients.FamilyMember

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Eigenforms
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
open Finset Filter UpperHalfPlane
open scoped Classical ComplexConjugate ModularForm Modular
variable {r M N : ℕ}

open Arithmetic Jet Arcs Coordinates IntermediateField
variable {I : Type} {k : I → ℕ} [NeZero N] {K : IntermediateField ℚ ℂ}
variable (P : ∀ r, ∀ s : Weight.Newform r, PrimitivePlane s)

open Density Filter
open scoped Topology

theorem member_density (u : Member) (h : Fits N u)
    (hself : ∀ s : Weight.Newform u.r, SelfCM s → CM s)
    (hk : algs ≤ K) (hi : AlgebraicIndependent K (ratio (P u.r) (N := N^2)))
    (hp : primeZeros u.r) {q : ℕ} (hq : 0 < q) (b : ℕ) :
    densityClaims u.coefficients q b := by
  obtain ⟨t,ht⟩ := h.2
  subst N
  obtain ⟨e,g,hb,_,hr,_⟩ := period_rank (P u.r) hself hk hi (u.atLevel h) u.data h.2
  rw [(polar_eq_algs u.form).mpr u.polar] at hr
  exact original_density hq b (u.atLevel h) u.data hb (fun _ hq b => hr.density hk hself hp hq b)

end Eigenforms
end MockCoefficients
