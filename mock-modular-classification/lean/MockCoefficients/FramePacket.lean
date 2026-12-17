module

public import MockCoefficients.FrameUpdate
public import MockCoefficients.FrameAverage

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Arcs Jet Monodromy Minors UpperHalfPlane CongruenceSubgroup PowerSeries
open scoped Matrix MatrixGroups Modular ModularForm
variable {Γ : Subgroup Change} {w q b h p r : ℕ} {B f : PowerSeries ℂ}
variable {v : (PowerSeries ℂ)ˣ}

theorem packet_first (hv : X * v.val * P = Q) (p h : ℕ) (B f : PowerSeries ℂ) :
    packet v p h B (wr P Q) f 1 = Q * P * (B^(p+1) * wr P Q) * shifted h f := by
  have he := packet_rule hv (wr_ne hv) p h 0 B f
  simp only [Nat.cast_zero,zero_add,zero_mul,one_mul,sub_zero] at he
  rw [he,shifted]
  simp only [packet,exactPart,pow_zero,one_mul]
  ring

theorem class_first (hW : Class Γ w 0 6 0 0 (wr P Q)) (hA : Class Γ w 0 4 0 0 (Q*P))
    (hb : Class Γ w 0 1 0 0 B) (hv : X * v.val * P = Q)
    (hf : Class Γ w h (r+2) b 0 (shifted h f)) (p : ℕ) :
    Class Γ w h (r+(p+13)*1) b r (packet v p h B (wr P Q) f 1) := by
  have he := (hA.mul ((hb.pow (p+1)).mul hW)).mul hf
  simp only [zero_mul,zero_add,one_mul] at he
  rw [packet_first hv,show r+(p+13)*1 = 4+(p+1+6)+(r+2) by omega]
  exact he.raise le_rfl (Nat.zero_le _)

theorem class_packet (hw : 0 < w) (hΓ : Γ ≤ Gamma 4)
    (hB : Represents w 0 B (restrictH thetaSquare)) (hv : X * v.val * P = Q)
    (hW : Class Γ w 0 6 0 0 (wr P Q)) (hA : Class Γ w 0 4 0 0 (Q*P))
    (hf : Class Γ w h (r+2) b 0 (shifted h f)) (p i : ℕ) :
    Class Γ w h (r+(p+13)*(i+1)) b r (packet v p h B (wr P Q) f (i+1)) := by
  induction i with
  | zero => exact class_first hW hA (Class.of_scalar (base_scalar hΓ) hB) hv hf p
  | succ i ih =>
    let n := i+1
    let R := packet v p h B (wr P Q) f
    have he : (n+1:PowerSeries ℂ) * R (n+1) =
        update p h r n B (wr P Q) (Q*P) (R n) := by
      rw [update_eq]
      exact packet_rule hv (wr_ne hv) p h n B f
    have hh := (class_update hw hΓ hB hW hA ih).scale ((n+1:ℂ)⁻¹)
    change Class Γ w h (r+(p+13)*(n+1)) b r
      (((n+1:ℂ)⁻¹) • update p h r n B (wr P Q) (Q*P) (R n)) at hh
    rw [← he,PowerSeries.smul_eq_C_mul,← mul_assoc,inverse_step,one_mul] at hh
    exact hh

end FrameSpan
end MockCoefficients
