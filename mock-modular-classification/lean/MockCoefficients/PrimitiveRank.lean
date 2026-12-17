module

public import MockCoefficients.LabelAffine

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Eigenforms
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
open Finset Filter UpperHalfPlane
open scoped Classical ComplexConjugate ModularForm Modular
variable {r M N : ℕ}

open Arithmetic Jet Arcs Coordinates
variable {m w d : ℕ} {F G : ℂ → ℂ} {K : IntermediateField ℚ ℂ}
variable (P : ∀ s : Weight.Newform r, PrimitivePlane s) [NeZero N]

open IntermediateField CongruenceSubgroup

def onlyCM (g : CuspSpace N r) :=
  ∀ i, (eigenBasis N r).repr g i ≠ 0 → CM i.f

def activeRatio (g : CuspSpace N r) (j : ActiveClass g) : ℂ := ratio P j.val

def exactSupport (g : CuspSpace N r) (B : ActiveClass g → CuspSpace N r) :=
  ∀ j i, (eigenBasis N r).repr (B j) i ≠ 0 ↔
    Twisted i.f (representative j.val) ∧ (eigenBasis N r).repr g i.bar ≠ 0

/-- a is in the specified width and a' in normalized period-one coordinates.
The rank counts precisely the occupied non-CM twist classes. -/
def rankClaims (K E : IntermediateField ℚ ℂ) (a a' : ℕ → ℂ)
    (g : CuspSpace N r) (y : ActiveClass g → ℂ) : Prop :=
  ∃ _ : Fintype (ActiveClass g),
  let count := (Fintype.card (ActiveClass g) : Cardinal)
  generated algs a = generated E y ∧ AlgebraicIndependent K y ∧
  ∃ (b : ℕ → ℂ) (B : ActiveClass g → CuspSpace N r),
    LinearIndependent ℂ B ∧ exactSupport g B ∧
    MockCoefficients.expansion E a' b (MockCoefficients.weight r) (fun n j => cuspRows N r (B j) n) y ∧
    (E = algs →
      Algebra.trdeg algs (adjoin algs (Set.range a)) = count ∧
      Algebra.trdeg K (adjoin K (Set.range a)) = count ∧
      ∀ n, a' n ∈ algs ↔ ∀ j, cuspRows N r (B j) n = 0)

theorem primitive_rank (hself : ∀ s : Weight.Newform r, SelfCM s → CM s)
    (hk : algs ≤ K) (hind : AlgebraicIndependent K (ratio P (N := N)))
    (hm : Maass N r F G)
    (hi : ∀ γ ∈ Gamma1 N, restrictH F ∣[-(r:ℤ)] γ = restrictH F)
    (c : CuspData 1 d F G) (g : CuspSpace N r) (hg : restrictH G = (g : ℍ → ℂ)) :
    let a := sequence 1 d r F G
    let E := polarField (-(r:ℤ)) (restrictH F)
    rankClaims K E a a g (activeRatio P g) ∧
    ((∀ n, a n ∈ algs) ↔ Polar algs (-(r:ℤ)) (restrictH F) ∧ onlyCM g) := by
  intro a E
  let := Fintype.ofFinite (TwistClass r N)
  let := Fintype.ofFinite (Copy r N)
  obtain ⟨he,hy,hc,b,B,hl,hs,hb,hr⟩ := (primitiveData P N).rank hm hi c g hg
    (labels_affine P hself) hk hind
  rw [all_active_cm P g] at hc
  refine ⟨⟨_,he,hy,b,B,hl,?_,hb,hr⟩,hc⟩
  intro j i
  refine (hs j i).trans (and_congr (tag_some i j.val) ?_)
  change (shadowBasis N r).repr g i ≠ 0 ↔ _
  rw [paired_coordinate]

end Eigenforms
end MockCoefficients
