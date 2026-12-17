module

public import MockCoefficients.ResidueCoefficients
public import MockCoefficients.BolObstruction
public import MockCoefficients.TensorObstruction

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Jet
open Complex Projection Filter Function
open scoped ComplexConjugate Topology ContDiff Classical

open UpperHalfPlane hiding I
open Arcs Coordinates Finset
open scoped Modular ModularForm

variable {M r q w d : ℕ} {F G : ℂ → ℂ} {z : ℂ}
variable {U V : ℂ → ℂ}

theorem WithShadow.sub (h : WithShadow r F G) (h' : WithShadow r U V) :
    WithShadow r (F-U) (G-V) := by
  refine ⟨fun z hz => (h.smooth z hz).sub (h'.smooth z hz),
    fun z hz => (h.holo z hz).sub (h'.holo z hz),?_⟩
  intro u hu
  have hh : db (F-U) u = db F u - db U u := by
    apply eq_sub_of_add_eq
    rw [db,← diff_add (F := F-U)
      (((h.smooth u hu).sub (h'.smooth u hu)).differentiableAt (by simp))
      ((h'.smooth u hu).differentiableAt (by simp)),sub_add_cancel]
  rw [Pi.sub_apply,← h.shadow _ hu,← h'.shadow _ hu,xi_db,xi_db,xi_db,hh]
  simp only [map_sub,mul_sub]

theorem Maass.sub (h : Maass M r F G) (k : Maass M r U V) :
    Maass M r (F-U) (G-V) := by
  have he : restrictH (F-U) = restrictH F - restrictH U := rfl
  refine ⟨h.toWithShadow.sub k.toWithShadow,h.level,?_,?_,?_⟩
  · intro γ hγ
    rw [he,SlashAction.sub_slash,h.invariant γ hγ,k.invariant γ hγ]
  · intro γ
    rw [he,SlashAction.sub_slash,sub_eq_add_neg,← neg_one_smul ℂ (restrictH U ∣[-(r:ℤ)] γ)]
    exact .add (h.growth γ) (.smul (by trivial) (k.growth γ))
  · intro γ
    rw [show restrictH (G-V) = restrictH G - restrictH V from rfl,SlashAction.sub_slash]
    have ht := (h.vanishes γ).sub (k.vanishes γ)
    rw [sub_zero] at ht
    exact ht

theorem depleted_form (h : Maass M r F G) (w : ℕ) (hq : 0 < q) :
    Maass (M*q^2) r (F - project w q 0 F) (G - projectedShadow w q 0 G) := by
  have hm : Maass (M*q^2) r F G := by
    rw [mul_comm]
    exact Arithmetic.raise_level h (pow_pos hq _)
  exact hm.sub (h.projected hq w 0)

end Jet
end MockCoefficients
