module

public import MockCoefficients.FrameCalculus
public import MockCoefficients.FrameBracket

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Arcs Jet Monodromy Minors UpperHalfPlane CongruenceSubgroup PowerSeries
open scoped Matrix MatrixGroups Modular ModularForm
variable {Γ : Subgroup Change} {w h b p r n : ℕ} {B : PowerSeries ℂ}

def update (p h r n : ℕ) (B W A R : PowerSeries ℂ) :=
  A * B^p * (W * liftStep B h (r+(p+13)*n) r R -
    ((2:ℂ)*n) • (liftStep B 0 6 0 W * R)) - (n:ℂ) • (factor p B W * R)

theorem update_eq (p h r n : ℕ) (B W A R : PowerSeries ℂ) :
    update p h r n B W A R =
      A * (B^(p+1)*W*(euler R - h * R) - n * potential p B W * R)
        - n * factor p B W * R := by
  simp only [update,liftStep,shifted,PowerSeries.smul_eq_C_mul,potential,pow_succ,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero,map_mul,map_natCast,map_ofNat]
  ring

theorem class_factor (p : ℕ) {W : PowerSeries ℂ} (hb : Class Γ w 0 1 0 0 B)
    (hw : Class Γ w 0 6 0 0 W) :
    Class Γ w 0 (p+13) 0 0 (factor p B W) := by
  simpa only [factor,one_mul,zero_mul,zero_add,show p+1+6*2 = p+13 by omega] using
    (hb.pow (p+1)).mul (hw.pow 2)

theorem class_update (hw : 0 < w) (hΓ : Γ ≤ Gamma 4)
    (hB : Represents w 0 B (restrictH thetaSquare))
    {W A R : PowerSeries ℂ} (hW : Class Γ w 0 6 0 0 W)
    (hA : Class Γ w 0 4 0 0 A) (hR : Class Γ w h (r+(p+13)*n) b r R) :
    Class Γ w h (r+(p+13)*(n+1)) b r (update p h r n B W A R) := by
  have hb := Class.of_scalar (base_scalar hΓ) hB
  have h₁ := hW.mul (hR.lift hΓ hw hB)
  have h₂ := (hW.lift hΓ hw hB).mul hR
  rw [show 6+3+(r+(p+13)*n) = 6+(r+(p+13)*n+3) by omega] at h₂
  have h₃ := (hA.mul (hb.pow p)).mul (h₁.sub (h₂.scale (2*n)))
  have h₄ := ((class_factor p hb hW).mul hR).scale n
  simp only [zero_mul,zero_add,one_mul] at h₃ h₄
  rw [Nat.mul_succ,show r+((p+13)*n+(p+13)) = p+13+(r+(p+13)*n) by omega]
  rw [show 4+p+(6+(r+(p+13)*n+3)) = p+13+(r+(p+13)*n) by omega] at h₃
  exact h₃.sub h₄

end FrameSpan
end MockCoefficients
