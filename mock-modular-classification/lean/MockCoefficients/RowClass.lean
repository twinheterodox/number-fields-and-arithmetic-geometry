module

public import MockCoefficients.RowTransform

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

open UpperHalfPlane
variable {V : TensorIndex r → ℂ → ℂ} {F : ℂ → ℂ} {Q : Row → ℂ}

def sectionValue (V : TensorIndex r → ℂ → ℂ) (Q : Row → ℂ) (x z : ℂ) :=
  (-1:ℂ)^r * corrected V Q (1,-x) z

theorem section_eq (V : TensorIndex r → ℂ → ℂ) (Q : Row → ℂ) (x : ℂ) :
    sectionValue V Q x = fun z => contraction V x z - (-1:ℂ)^r * Q (1,-x) := by
  funext z
  simp only [sectionValue,corrected,shift,Eichler.eval,mul_sub,mul_sum,contraction,
    polynomialRead,Eichler.slope,vec,mul_assoc]

theorem section_poly (hs : SlopePoly Q r) (V : TensorIndex r → ℂ → ℂ) (z : ℂ) :
    ∃ p : ℂ[X], p.natDegree ≤ r ∧ ∀ x, sectionValue V Q x z = p.eval x := by
  obtain ⟨p,hp,ep⟩ := contraction_poly V z
  obtain ⟨q,hq,eq⟩ := hs
  refine ⟨p - C ((-1:ℂ)^r)*q,?_,fun x => ?_⟩
  · exact natDegree_sub_le _ _ |>.trans (max_le hp ((natDegree_C_mul_le _ _).trans hq))
  · rw [section_eq,eval_sub,eval_mul,eval_C]
    dsimp only
    rw [ep,eq]

theorem section_transform (hv : tensorPrimitive r F V)
    (hQ : ∀ v t, Q (ray t v) = Q v * t ^ r) {g : Change}
    (hg : restrictH F ∣[((r+2:ℕ):ℤ)] g = restrictH F)
    (hc : ∀ v, Q v - Q (act g v) = shift (discrepancy V g) v)
    (z : ℍ) (x : ℂ) (hx : den g x ≠ 0) :
    den g x ^ r * sectionValue V Q (mob g x) (g • z : ℍ) = sectionValue V Q x z := by
  unfold sectionValue
  rw [mul_left_comm,← corrected_ray hQ,corrected_action hv hg hc,act_slope g x hx]

theorem track_dense [NeZero M] (hΓ : Gamma M ≤ Γ) (hv : tensorPrimitive r F V)
    (hf : ∀ g ∈ Γ, restrictH F ∣[((r+2:ℕ):ℤ)] g = restrictH F)
    (hne : holClass Γ r F ≠ 0) (n : ℕ) : LeastStep (track Γ (discrepancy V)) n := by
  by_contra hn
  obtain ⟨Q,hs,hQ,hc⟩ := track_correction hΓ (hv.cocycle hf) hn
  apply hne
  rw [holClass,LinearMap.coe_mk,AddHom.coe_mk,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  have hd (x z : ℂ) (hz : z ∈ upper) :
      HasDerivAt (sectionValue V Q x) (F z * (x-z)^r) z := by
    rw [section_eq]
    exact (hv.read x hz).sub_const _
  refine ⟨sectionValue V Q,⟨fun u _ => section_poly hs V u,?_,?_⟩,?_⟩
  · exact fun x u hu =>
      ((hd x u hu).differentiableAt.restrictScalars ℝ).differentiableWithinAt
  · exact fun g hg => section_transform hv hQ (hf g hg) (hc g hg)
  · intro x u hu v
    rw [((hd x u hu).hasFDerivAt.restrictScalars ℝ).fderiv]
    simp [holDifferential,mul_comm]

end Monodromy
end MockCoefficients
