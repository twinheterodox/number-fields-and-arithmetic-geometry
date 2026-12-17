module

public import MockCoefficients.WronskianTrack
public import MockCoefficients.WronskianThreshold

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Arcs Jet Monodromy UpperHalfPlane
open scoped Matrix MatrixGroups Modular ModularForm

variable {r s m k : ℕ} {D : Change → ℂ} {Γ : Subgroup Change} {F : ℍ → ℂ}

abbrev Slots (s m : ℕ) := Fin (s+1) × Fin (m+1)

def label (r : ℕ) (D : Change → ℂ) (s m : ℕ) (i : Slots s m) :=
  mono D i.1.val (s-i.1.val-r*i.2.val) i.2.val

theorem coefficients {f : Change → ℂ} (h : Weighted r D s m f) :
    ∃ c : Slots s m → ℂ, ∑ i, c i • label r D s m i = f := by
  apply (Submodule.mem_span_range_iff_exists_fun ℂ).mp
  apply Submodule.span_mono _ h
  rintro _ ⟨a,b,j,he,hj,rfl⟩
  refine ⟨(⟨a,by omega⟩,⟨j,by omega⟩),?_⟩
  change mono D a (s-a-r*j) j = _
  rw [show s-a-r*j = b by omega]

def Profile (Γ : Subgroup Change) (k r s m : ℕ) (D : Change → ℂ) (F : ℍ → ℂ) :=
  ∀ z : ℍ, ∃ f, Weighted r D s m f ∧ ∀ g ∈ Γ, (F ∣[(k:ℤ)] g) z = f g

theorem Profile.span (h : Profile Γ k r s m D F) :
    ∃ b : Slots s m → ℍ → ℂ, ∀ g ∈ Γ,
      F ∣[(k:ℤ)] g ∈ Submodule.span ℂ (Set.range b) := by
  choose f hf he using h
  choose c hc using fun z => coefficients (hf z)
  refine ⟨fun i z => c z i,fun g hg => ?_⟩
  apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
  refine ⟨fun i => label r D s m i g,?_⟩
  funext z
  rw [he z g hg,← hc z]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem profile_contract {I K : Type} [Fintype I] [Field K] {B : I → ℍ → ℂ}
    (h : ∀ i, Profile Γ k r s m D (B i)) (σ : K →+* ℂ) (c : I → K) :
    Profile Γ k r s m D (contractRows σ c B) := by
  intro z
  choose f hf he using fun i => h i z
  refine ⟨_,weighted_sum univ (fun i g => σ (c i) * f i g) fun i => (hf i).scale (σ (c i)),fun g hg => ?_⟩
  simp only [ModularForm.SL_slash_apply,contractRows,Finset.sum_mul,mul_assoc]
  simp only [ModularForm.SL_slash_apply] at he
  simp_rw [he _ g hg]

end Wronskian
end MockCoefficients
