module

public import MockCoefficients.WronskianProfile
public import MockCoefficients.WronskianClearing

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Arcs Jet Monodromy UpperHalfPlane CongruenceSubgroup
open OAI.NumberTheory.Transcendence.MumfordTate.CForms
open scoped Matrix MatrixGroups Modular ModularForm

variable {r s m n L j a b : ℕ} {D : Change → ℂ} {Γ : Subgroup Change}
variable {H F : ℂ → ℂ}

def Tracked (Γ : Subgroup Change) (r : ℕ) (D : Change → ℂ) (H : ℂ → ℂ) :=
  ∀ z : ℍ, ∃ f, Weighted r D r 1 f ∧ ∀ g ∈ Γ, H (g • z : ℍ) = f g

theorem track_primitive {V : TensorIndex r → ℂ → ℂ}
    (hv : tensorPrimitive r F V) (hH : scalarPrimitive F H)
    (hf : ∀ g ∈ Γ, restrictH F ∣[((r+2:ℕ):ℤ)] g = restrictH F) :
    ∃ D, Tracked Γ r D H := by
  obtain ⟨c,hc⟩ := scalar_offset hv hH
  let D (g : Change) := discrepancy V g (fun _ => 1) + c
  refine ⟨D,fun z => ⟨_,track_weight D (fun b => V b z),fun g hg => ?_⟩⟩
  dsimp only [D]
  rw [hc,shift_bottom,add_right_comm (discrepancy _ _ _) c]
  have he := hv.discrepancy_eq (hf g hg) (fun _ => 1) z
  exact congrArg (· + c) (sub_eq_iff_eq_add.mp he)

theorem j_weight (r : ℕ) (D : Change → ℂ) (z : ℍ) :
    Weighted r D 1 0 (fun g => (g 1 0:ℂ)*jShift z + den g z*jValue z) := by
  simp only [mul_comm _ (jShift z),mul_comm _ (jValue z)]
  exact ((coordinate_weight r D 0).scale (jShift z)).add ((denominator_weight r D z).scale _)

theorem panel_profile (hΓ : Γ ≤ Gamma 4) (ht : Tracked Γ r D H)
    (he : a+b+r*j = s) (hj : j ≤ m) (hn : n ≤ L) :
    Profile Γ (6*s+2*L) r s m D (panel H a b j s n L) := by
  intro z
  obtain ⟨f,hf,hg⟩ := ht z
  have hd := ((denominator_weight r D z).scale (thetaSquare z)).pow a
  have hh := (((hd.mul ((j_weight r D z).pow b)).mul (hf.pow j))).scale
    (twistPart n L z * wValue z ^ (s-b))
  simp only [one_mul,zero_mul,zero_add,he] at hh
  refine ⟨_,hh.raise hj,fun g h => ?_⟩
  rw [panel_transform H (hΓ h) a j (by omega) hn,hg _ h,mul_comm (den g z) (thetaSquare z)]
  ring

end Wronskian
end MockCoefficients
