module

public import MockCoefficients.FramePacket
public import MockCoefficients.FrameAuxiliary

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Arcs Jet Monodromy Minors UpperHalfPlane CongruenceSubgroup PowerSeries
open scoped Matrix MatrixGroups Modular ModularForm
variable {R : Type} [CommRing R] {Γ : Subgroup Change} {w q h b r : ℕ}
variable {ρ : R →+* ℂ} {v : (PowerSeries R)ˣ} {f : PowerSeries ℂ}

def cost (p q : ℕ) := (p+13)+(2+q*2)

theorem full_class (hw : w ≠ 0) (hq : 0 < q) (hΓ : Γ ≤ Gamma 4)
    (hl : Γ ≤ Gamma (4*q^2*w)) (p : ℕ) :
    Class Γ w 0 (cost p q) 0 0 (fullFactor p (origin hw) q) :=
  (class_factor p (Class.of_scalar (base_scalar hΓ) (origin_exp hw))
    (Class.wr (Nat.pos_of_ne_zero hw) (P_class (Nat.pos_of_ne_zero hw) hq hl)
      (Q_class (Nat.pos_of_ne_zero hw) hq hl))).mul (class_shield (Nat.pos_of_ne_zero hw) hq hl)

theorem cleared_class (hw : w ≠ 0) (hq : 0 < q) (hΓ : Γ ≤ Gamma 4)
    (hl : Γ ≤ Gamma (4*q^2*w)) (hv : X * (send ρ v).val * P = Q)
    (hf : Class Γ w h (r+2) b 0 (shifted h f)) (p i : ℕ) :
    Class Γ w h (r+cost p q*(i+1)) b r (cleared ρ v p h q (origin hw) f i) := by
  have hw' := Nat.pos_of_ne_zero hw
  have hP := P_class hw' hq hl
  have hQ := Q_class hw' hq hl
  have he := class_packet hw' hΓ (origin_exp hw) hv (Class.wr hw' hP hQ) (hQ.mul hP) hf p i
  rw [cost,add_mul,← Nat.add_assoc]
  exact (he.mul (class_average hw' hq hl _)).neg

theorem fullCut_class (hw : w ≠ 0) (hq : 0 < q) (hΓ : Γ ≤ Gamma 4)
    (hl : Γ ≤ Gamma (4*q^2*w)) (hv : X * (send ρ v).val * P = Q)
    (hf : Class Γ w h (r+2) b 0 (shifted h f)) (p j N : ℕ) :
    Class Γ w (j*h) (j*r+cost p q*N) (j*b) (j*r)
      (fullCut ρ v p h q (origin hw) f j N) := by
  apply class_sum
  intro u hu
  have ht := class_prod univ (fun i => r + cost p q * (u i+1))
    (a := fun i => cleared ρ v p h q (origin hw) f (u i))
    (fun i _ => cleared_class hw hq hΓ hl hv hf p _)
  rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,card_univ,Fintype.card_fin] at ht
  have he := ((full_class hw hq hΓ hl p).pow (N-indexTotal u)).mul ht
  have hn := (mem_filter.mp hu).2
  have hh : cost p q * (N - indexTotal u) + (j*r+cost p q*indexTotal u) = j*r+cost p q*N := by
    rw [Nat.mul_sub]
    have := Nat.mul_le_mul_left (cost p q) hn
    omega
  simp only [zero_mul,zero_add] at he
  rw [← hh]
  exact he

end FrameSpan
end MockCoefficients
