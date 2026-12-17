module

public import MockCoefficients.RowFrame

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

open UpperHalfPlane
variable {F H : ℂ → ℂ} {B : ℍ → Row} {V : TensorIndex r → ℂ → ℂ}

/-- Polynomial relations in the two frame coordinates and one scalar primitive,
specialized on a single congruence orbit. -/
def IndependentAt (Γ : Subgroup Change) (B : ℍ → Row) (H : ℂ → ℂ) (z : ℍ) :=
  ∀ p : Row → ℂ[X], BoundedFamily p → (∀ i, Regular fun v => (p v).coeff i) →
    (∀ g ∈ Γ, (p (B (g • z))).eval (H (g • z : ℍ)) = 0) → ∀ v, p v = 0

theorem independent_at [NeZero M] (hΓ : Gamma M ≤ Γ) (hv : tensorPrimitive r F V)
    (hf : ∀ g ∈ Γ, restrictH F ∣[((r+2:ℕ):ℤ)] g = restrictH F)
    (hne : holClass Γ r F ≠ 0) (hH : scalarPrimitive F H)
    {z : ℍ} (hb : FrameAt Γ B z) : IndependentAt Γ B H z := by
  rintro p ⟨n,hp⟩ hreg hzero v
  obtain ⟨a,ha,ea⟩ := hb
  obtain ⟨q,hq,eq⟩ := scalar_shift hv hH hf z
  let u := frame a (B z)
  have hr : Relation ∅ n p := ⟨hp,hreg,fun _ _ h => h.elim⟩
  have hm : Moves ∅ u q :=
    ⟨(Regular.fst.mul (.scalar _)).add (Regular.snd.mul (.scalar _)),
     (Regular.fst.mul (.scalar _)).add (Regular.snd.mul (.scalar _)),hq,fun _ _ h => h.elim⟩
  have ht := hr.translate hm
  have hrel : Relation (track Γ (discrepancy V)) n (fun w => taylor (q w) (p (u w))) := by
    refine ⟨ht.1,ht.2.1,?_⟩
    rintro w s ⟨g,hg,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rw [taylor_eval,← eq g hg]
    have heq := hzero g hg
    rw [ea g hg] at heq
    exact heq
  obtain ⟨w,rfl⟩ := frame_onto ha v
  have he := track_dense hΓ hv hf hne n _ hrel w
  apply radial_ext
  intro x
  have e := taylor_eval (q w) (p (u w)) (x-q w)
  rw [he,eval_zero,sub_add_cancel] at e
  exact e.symm.trans eval_zero.symm

theorem independence [NeZero M] (hΓ : Gamma M ≤ Γ) (hr : DifferentiableOn ℂ F upper)
    (hf : ∀ g ∈ Γ, restrictH F ∣[((r+2:ℕ):ℤ)] g = restrictH F)
    (hne : holClass Γ r F ≠ 0) (hH : scalarPrimitive F H)
    {z : ℍ} (hb : FrameAt Γ B z) : IndependentAt Γ B H z := by
  obtain ⟨V,hv⟩ := all_tensor_primitives hr r
  exact independent_at hΓ hv hf hne hH hb

end Monodromy
end MockCoefficients
