module

public import MockCoefficients.RowIndependence
public import MockCoefficients.LaurentPrimitive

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
variable {w d : ℕ} {F : ℂ → ℂ} {a : ℕ → ℂ}

theorem first_primitive (h : FourierAt w d F a) (h0 : a d = 0) :
    ∃ H, FourierAt w d H (inverseBolCoeff w d 0 a) ∧ scalarPrimitive (Jet.scale • F) H := by
  obtain ⟨H,hh,hs⟩ := h.inverse_bol h0 0
  refine ⟨H,hh,fun z hz => ?_⟩
  have he := hs.derivative z hz
  rw [bol,zero_add,pow_one,Function.iterate_one,dz_holo (hh.holo hz),div_eq_iff scale_ne] at he
  rw [Pi.smul_apply,smul_eq_mul,mul_comm,← he]
  exact (hh.holo hz).hasDerivAt

theorem first_independent [NeZero M] (hΓ : Gamma M ≤ Γ) (h : FourierAt w d F a)
    (h0 : a d = 0) (hf : Invariant Γ (r+2) F) (hne : holClass Γ r F ≠ 0) :
    ∃ H, FourierAt w d H (inverseBolCoeff w d 0 a) ∧
      ∀ (B : ℍ → Row) (z : ℍ), FrameAt Γ B z → IndependentAt Γ B H z := by
  obtain ⟨H,hh,hH⟩ := first_primitive h h0
  refine ⟨H,hh,fun _ _ hb => independence (r := r) hΓ ?_ ?_ ?_ hH hb⟩
  · exact fun z hz => ((h.holo hz).const_smul Jet.scale).differentiableWithinAt
  · intro g hg
    change (Jet.scale • restrictH F) ∣[((r+2:ℕ):ℤ)] g = Jet.scale • restrictH F
    rw [ModularForm.SL_smul_slash,hf g hg]
  · rw [map_smul]
    exact smul_ne_zero scale_ne hne

end Monodromy
end MockCoefficients
