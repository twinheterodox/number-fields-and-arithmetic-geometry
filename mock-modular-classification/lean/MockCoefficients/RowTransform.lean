module

public import MockCoefficients.RowTrack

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

open Coordinates UpperHalfPlane
variable {V : TensorIndex r → ℂ → ℂ} {F : ℂ → ℂ} {Q : Row → ℂ}

theorem shift_action (g : Change) (x : TensorIndex r → ℂ) (v : Row) :
    shift (tensorAction g x) v = shift x (act g v) := by
  have he (j : Fin 2) : vec (act g v) j = ∑ k : Fin 2, vec v k * g k j := by
    fin_cases j <;> rw [Fin.sum_univ_two] <;> rfl
  have h (b : TensorIndex r) :
      (∑ a, Eichler.tensor (vec v) a * Eichler.rep g a b) = Eichler.tensor (vec (act g v)) b := by
    simpa only [Eichler.tensor,Eichler.rep,he,prod_mul_distrib] using
      (Fintype.prod_sum (fun i k => vec v k * (g k (b i) : ℂ))).symm
  simp only [shift,Eichler.eval,tensorAction,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul,h]

theorem shift_add (x y : TensorIndex r → ℂ) (v : Row) :
    shift (x+y) v = shift x v + shift y v := by
  simp only [shift,Eichler.eval,Pi.add_apply,mul_add,sum_add_distrib]

def corrected (V : TensorIndex r → ℂ → ℂ) (Q : Row → ℂ) (v : Row) (z : ℂ) :=
  shift (fun b => V b z) v - Q v

theorem corrected_action (hv : tensorPrimitive r F V) {g : Change}
    (hg : restrictH F ∣[((r+2:ℕ):ℤ)] g = restrictH F)
    (hc : ∀ v, Q v - Q (act g v) = shift (discrepancy V g) v) (v : Row) (z : ℍ) :
    corrected V Q v (g • z : ℍ) = corrected V Q (act g v) z := by
  have he : (fun b => V b (g • z : ℍ)) =
      discrepancy V g + tensorAction g (fun b => V b z) :=
    funext fun b => (sub_eq_iff_eq_add.mp (hv.discrepancy_eq hg b z))
  unfold corrected
  rw [he,shift_add,shift_action,← hc]
  ring

theorem corrected_ray (hQ : ∀ v t, Q (ray t v) = Q v * t ^ r)
    (V : TensorIndex r → ℂ → ℂ) (v : Row) (t z : ℂ) :
    corrected V Q (ray t v) z = t ^ r * corrected V Q v z := by
  rw [corrected,corrected,shift_ray,hQ,mul_sub,mul_comm (Q v)]

theorem act_slope (g : Change) (x : ℂ) (hx : den g x ≠ 0) :
    act g (ray (den g x) (1,-mob g x)) = (1,-x) := by
  rw [act_ray]
  apply Prod.ext
  · simpa [ray,act,Eichler.coeff,Eichler.slope,sub_eq_add_neg] using coeff_mob g x hx 0
  · simpa [ray,act,Eichler.coeff,Eichler.slope,sub_eq_add_neg] using coeff_mob g x hx 1

end Monodromy
end MockCoefficients
