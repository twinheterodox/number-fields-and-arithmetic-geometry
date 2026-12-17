module

public import MockCoefficients.ClassPullback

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

open CongruenceSubgroup
open scoped Matrix MatrixGroups

/-- Reflection of the base and the affine polynomial coordinate.
The coefficients of the differential are acted on linearly. -/
def reflection (M : ℕ) : Substitution (Gamma1 M) (Gamma1 M) where
  a := -1
  base := -conjCLE.toContinuousLinearMap
  pos := by
    intro z hz
    change 0 < (-conj z).im
    simpa using (show 0 < z.im from hz)
  lift := by
    intro γ hγ
    have ht := γ.det_coe
    rw [Matrix.det_fin_two] at ht
    let g : Change := ⟨!![γ 0 0, -γ 0 1; -γ 1 0, γ 1 1],by simpa [Matrix.det_fin_two] using ht⟩
    obtain ⟨ha,hd,hc⟩ := (Gamma1_mem M _).mp hγ
    refine ⟨g,?_,?_,?_,?_⟩
    · rw [Gamma1_mem]
      exact ⟨ha,hd,show ((-γ 1 0 : ℤ) : ZMod M) = 0 by simp [hc]⟩
    · intro x
      simp [den,lin,g]
    · intro x
      simp [mob,frac,lin,g]
      ring
    · intro z
      change mob g (-conj z) = -conj (mob γ z)
      simp [mob,frac,lin,g]
      ring

def sharp (f : ℂ → ℂ) (z : ℂ) := conj (f (-conj z))

theorem sharp_twice (f : ℂ → ℂ) : sharp (sharp f) = f := by
  funext z
  simp [sharp]

theorem reflection_square (M r : ℕ) (u : DifferentialClass (Gamma1 M) r) :
    (reflection M).pullClass r ((reflection M).pullClass r u) = u := by
  obtain ⟨A,rfl⟩ := (exactForms (Gamma1 M) r).mkQ_surjective u
  rw [Substitution.apply_class,Substitution.apply_class]
  congr 1
  funext x z v
  change A (-1*(-1*x)) (-conj (-conj z)) (-conj (-conj v)) = A x z v
  simp

/-- The antiholomorphic line paired with f involves f-sharp,
also when the eigenvalues are nonreal. -/
theorem reflection_hol (M r : ℕ) (f : ℂ → ℂ) :
    (reflection M).pullClass r (holClass (Gamma1 M) r f) =
      ((-1:ℂ)^(r+1)) • antiClass (Gamma1 M) r (sharp f) := by
  change (reflection M).pullClass r ((exactForms (Gamma1 M) r).mkQ (holDifferential r f)) = _
  rw [Substitution.apply_class,antiClass,← map_smul]
  congr 1
  funext x z v
  change holDifferential r f (-1*x) (-conj z) (-conj v) =
    (-1:ℂ)^(r+1) * antiDifferential r (sharp f) x z v
  rw [holDifferential,antiDifferential,sharp,starRingEnd_self_apply,
    show -1*x - -conj z = -1*(x-conj z) by ring,mul_pow,pow_succ]
  ring

end Jet
end MockCoefficients
