module

public import MockCoefficients.ClassReflection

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
variable {L N : ℕ}

/-- The integral change of group for the old copy indexed by d. -/
theorem old_lift (hn : L*d ∣ N) (γ : Change) (hγ : γ ∈ Gamma1 N) :
    ∃ g ∈ Gamma1 L, (∀ x, den g (d*x) = den γ x) ∧ (∀ x, mob g (d*x) = d * mob γ x) := by
  obtain ⟨ha,hb,hc⟩ := (Gamma1_mem N _).mp hγ
  have hx : ((L*d:ℕ):ℤ) ∣ γ 1 0 :=
    dvd_trans (by exact_mod_cast hn : ((L*d:ℕ):ℤ) ∣ N)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc)
  obtain ⟨c,he⟩ := hx
  rw [Nat.cast_mul] at he
  have ht := γ.det_coe
  rw [Matrix.det_fin_two,he] at ht
  let g : Change := ⟨!![γ 0 0, (d:ℤ)*γ 0 1; (L:ℤ)*c, γ 1 1],by
    simp [Matrix.det_fin_two]
    linear_combination ht⟩
  have hg : g ∈ Gamma1 L := by
    let φ := ZMod.castHom ((dvd_mul_right L d).trans hn) (ZMod L)
    rw [Gamma1_mem]
    refine ⟨?_,?_,?_⟩
    · exact (show (γ 0 0:ZMod L) = 1 by simpa using congrArg φ ha)
    · exact (show (γ 1 1:ZMod L) = 1 by simpa using congrArg φ hb)
    · change (((L:ℤ)*c:ℤ):ZMod L) = 0
      simp
  have hd (x : ℂ) : den g (d*x) = den γ x := by
    simp [den,lin,g,he]
    ring
  refine ⟨g,hg,hd,fun x => ?_⟩
  change lin (g 0 0) (g 0 1) (d*x) / den g (d*x) = d * (lin (γ 0 0) (γ 0 1) x / den γ x)
  rw [hd,← mul_div_assoc]
  congr 1
  simp [lin,g]
  ring

def oldSub (hd : 0 < d) (hn : L*d ∣ N) : Substitution (Gamma1 L) (Gamma1 N) where
  a := d
  base := (d:ℂ) • ContinuousLinearMap.id ℝ ℂ
  pos := fun _ hu => Arithmetic.dilate_upper hd hu
  lift := by
    intro γ hγ
    obtain ⟨g,hg,h₁,h₂⟩ := old_lift hn γ hγ
    exact ⟨g,hg,h₁,h₂,h₂⟩

theorem old_hol_pull (hd : 0 < d) (hn : L*d ∣ N) (r : ℕ) (f : ℂ → ℂ) :
    (oldSub hd hn).pullClass r (holClass (Gamma1 L) r f) =
      (d:ℂ)^(r+1) • holClass (Gamma1 N) r (Arithmetic.dilate d f) := by
  change (oldSub hd hn).pullClass r ((exactForms (Gamma1 L) r).mkQ (holDifferential r f)) =
    (d:ℂ)^(r+1) • (exactForms (Gamma1 N) r).mkQ (holDifferential r (Arithmetic.dilate d f))
  rw [Substitution.apply_class,← map_smul]
  congr 1
  funext x z v
  change holDifferential r f (d*x) (d*z) (d*v) =
    (d:ℂ)^(r+1) * holDifferential r (Arithmetic.dilate d f) x z v
  rw [holDifferential,holDifferential,← mul_sub,mul_pow,pow_succ,Arithmetic.dilate]
  ring

def oldClass (hd : 0 < d) (hn : L*d ∣ N) (r : ℕ) :
    DifferentialClass (Gamma1 L) r →ₗ[ℂ] DifferentialClass (Gamma1 N) r :=
  ((d:ℂ)^(r+1))⁻¹ • (oldSub hd hn).pullClass r

theorem old_hol (hd : 0 < d) (hn : L*d ∣ N) (r : ℕ) (f : ℂ → ℂ) :
    oldClass hd hn r (holClass (Gamma1 L) r f) =
      holClass (Gamma1 N) r (Arithmetic.dilate d f) := by
  have hx : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [oldClass,LinearMap.smul_apply,old_hol_pull,inv_smul_smul₀ (pow_ne_zero _ hx)]

theorem old_reflection (hd : 0 < d) (hn : L*d ∣ N) (r : ℕ)
    (u : DifferentialClass (Gamma1 L) r) :
    oldClass hd hn r ((reflection L).pullClass r u) =
      (reflection N).pullClass r (oldClass hd hn r u) := by
  obtain ⟨A,rfl⟩ := (exactForms (Gamma1 L) r).mkQ_surjective u
  rw [oldClass,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,
    Substitution.apply_class,Substitution.apply_class,Substitution.apply_class,Substitution.apply_class]
  congr 2
  funext x z v
  change A (-1*(d*x)) (-conj (d*z)) (-conj (d*v)) =
    A (d*(-1*x)) (d*(-conj z)) (d*(-conj v))
  simp

end Jet
end MockCoefficients
