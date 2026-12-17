module

public import MockCoefficients.FrameFullCut
public import MockCoefficients.FrameBol

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Arcs Jet Monodromy Minors UpperHalfPlane CongruenceSubgroup PowerSeries
open scoped Matrix MatrixGroups Modular ModularForm
variable {Γ : Subgroup Change} {w q m b r n L j d s : ℕ} {K : Type} [Field K]
variable {v : (PowerSeries (IntegralPart K))ˣ} {f : PowerSeries K} {σ : K →+* ℂ}

def polynomialFactor (n L : ℕ) (z : ℂ) := numFun z ^ n * denFun z ^ (L-n)

theorem poly_scalar (hΓ : Γ ≤ Gamma 4) (hn : n ≤ L) :
    Scalar Γ (2*L) 0 (polynomialFactor n L) := by
  have he := ((ratio_scalar hΓ).pow n).mul ((square_scalar hΓ).pow (L-n))
  rw [← Nat.mul_add,Nat.add_sub_of_le hn,zero_mul,zero_mul,zero_add] at he
  exact he

theorem aux_class (σ : K →+* ℂ) (hw : w ≠ 0) (hΓ : Γ ≤ Gamma 4)
    (a : ℕ) (hb : b ≤ s) (hn : n ≤ L) (l : ℕ) :
    Class Γ w (2*l) (2*L+(6*s+(a+b))) 0 (a+b)
      (PowerSeries.map σ (weightSeries K hw a b s n L l)) := by
  have ht := ((poly_scalar hΓ hn).layers w 0).mul (base_layers (Nat.pos_of_ne_zero hw) hΓ a hb)
  simp only [zero_add] at ht
  refine ⟨_,ht,fun z => ?_⟩
  have he := weight_expands hw σ a b s n L l z
  have hd : jacobiTheta z ^ 4 = denFun z := by rw [denFun,thetaSquare,← pow_mul]
  rw [weightValue,hd,mul_comm _ (Periodic.qParam w z ^ l)] at he
  simp only [coeff_map,RingHom.id_apply,pow_mul (commonParam w z),common_width]
  exact he

theorem witness_class (hw : w ≠ 0) (hq : 0 < q) (hΓ : Γ ≤ Gamma 4)
    (hl : Γ ≤ Gamma (4*q^2*w)) (hv : X * (send (embed σ) v).val * P = Q)
    (hf : ∀ D, Class Γ w (2*d) (r+2) b 0 (shifted (2*d) (scaled σ D f)))
    (p N D : ℕ) (i : Window r m × Fin (L+1)) :
    Class Γ w (2*d*(4*m)) (2*L+7*(r*(4*m))+cost p q*N) (4*m*b) (r*(4*m))
      (fullFactor p (origin hw) q ^ N * witness σ hw r m d q L N D v f i) := by
  let j := heightIndex i.1
  have hj : j ≤ 4*m := height_bound i.1
  have hd := aux_class σ hw hΓ (baseIndex i.1) (slope_bound i.1)
    (Nat.le_of_lt_succ i.2.isLt) (d*(4*m-j))
  have he := hd.mul (fullCut_class hw hq hΓ hl hv (hf D) p j N)
  have h₁ : baseIndex i.1 + slopeIndex i.1 + j*r = r*(4*m) := by
    rw [window_weight,Nat.mul_comm j,← Nat.mul_add,Nat.sub_add_cancel hj]
  have h₂ : 2*(d*(4*m-j))+j*(2*d) = 2*d*(4*m) := by
    rw [← Nat.mul_assoc,Nat.mul_comm j,← Nat.mul_add,Nat.sub_add_cancel hj]
  have h₃ : 2*L+(6*(r*(4*m))+(baseIndex i.1+slopeIndex i.1))+(j*r+cost p q*N) =
      2*L+7*(r*(4*m))+cost p q*N := by omega
  rw [h₂,h₃,zero_add,h₁] at he
  have : NeZero q := ⟨hq.ne'⟩
  rw [witness,mul_smul_comm,mul_left_comm _ (PowerSeries.map σ _),clear_total hv]
  exact (he.raise (Nat.mul_le_mul_right _ hj) le_rfl).scale _

end FrameSpan
end MockCoefficients
