module

public import MockCoefficients.AnyPoles
public import MockCoefficients.PeriodEntries
public import MockCoefficients.BettiDirection

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Headline
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
open Arcs Jet Coordinates Arithmetic Eigenforms Period
open Finset Filter UpperHalfPlane CongruenceSubgroup IntermediateField
open scoped Classical ComplexConjugate ModularForm Modular MatrixGroups
variable {r M N w d : ℕ} {F G : ℂ → ℂ}

/-- A weak algebraic differential together with its explicit polynomial
primitive for the difference of the two realizations. -/
def realizes (s : Weight.Newform r) (v : ℍ → ℂ) (b t : ℂ) : Prop :=
  ∃ S, PolynomialSection (Gamma1 s.level) r S ∧
    ∀ x, ∀ z ∈ upper, ∀ u, fderiv ℝ (S x) z u =
      (v (ofComplex z) + b * s (ofComplex z)) * (x-z)^r * u -
      t * s (ofComplex (-conj z)) * (x-conj z)^r * conj u

/-- The two comparison columns and the algebraic Betti matrix for the
real involution are given in a basis adapted to the holomorphic line.
X goes from Betti to de Rham. -/
structure PlaneInput (s : Weight.Newform r) where
  v : ℍ → ℂ
  b : ℂ
  t : ℂ
  X : PairMatrix
  C : algs × algs × algs × algs
  essential : Essential s.level ((r+2:ℕ):ℤ) v
  algebraic : ∀ n, rows s.level v n ∈ algs
  nonzero : t ≠ 0
  integral : realizes s v b t
  determinant : tauLine ^ (r+1) * X.val.det ∈ algs
  direction : let x := entries (fun _ : Unit => X)
              ∃ c : ℂ, other () x + b • hol () x = c • betti C (hol () x)

/-- Period degree for finite families of unrelated non-CM newforms.
The rank of the mock coefficient field is a conclusion. -/
def degreeInput (P : ∀ s : Weight.Newform r, PlaneInput s) : Prop :=
  ∀ {J : Type} [Finite J] (u : J → Weight.Newform r),
    (∀ j, ¬ CM (u j)) → (∀ i j, Twisted (u i) (u j) → i = j) →
    Algebra.trdeg algs (adjoin algs (Set.range (entries (fun j => (P (u j)).X)))) =
      1 + 3 * (Nat.card J : Cardinal)

theorem plane_relation {s : Weight.Newform r} {v : ℍ → ℂ} {b t : ℂ} (h : realizes s v b t) :
    classAt (Gamma1 s.level) r v + b • classAt (Gamma1 s.level) r s =
      t • antiClass (Gamma1 s.level) r ((s.bar : ℍ → ℂ) ∘ ofComplex) := by
  apply sub_eq_zero.mp
  change (exactForms (Gamma1 s.level) r).mkQ (holDifferential r (v ∘ ofComplex)) +
      b • (exactForms (Gamma1 s.level) r).mkQ
        (holDifferential r ((s : ℍ → ℂ) ∘ ofComplex)) -
      t • (exactForms (Gamma1 s.level) r).mkQ
        (antiDifferential r ((s.bar : ℍ → ℂ) ∘ ofComplex)) = 0
  rw [← map_smul,← map_smul,← map_add,← map_sub,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  obtain ⟨S,hS,hf⟩ := h
  refine ⟨S,hS,fun x z hz u => ?_⟩
  let y : ℍ := ⟨-conj z,by simp [show 0 < z.im from hz]⟩
  have he : s.bar (ofComplex z) = conj (s (ofComplex (-conj z))) := by
    have hi : ofComplex z = (⟨z,hz⟩ : ℍ) := ofComplex_apply (⟨z,hz⟩ : ℍ)
    rw [hi,show ofComplex (-conj z) = y from ofComplex_apply y]
    apply Weight.Newform.bar_apply
    change z = -conj (-conj z)
    simp
  rw [hf _ _ hz]
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,holDifferential,
    antiDifferential,Function.comp_apply,he,starRingEnd_self_apply]
  ring

def planes (P : ∀ s : Weight.Newform r, PlaneInput s) (s : Weight.Newform r) : PrimitivePlane s :=
  ⟨(P s).v,(P s).b,(P s).t,(P s).essential,(P s).algebraic,
    (P s).nonzero,plane_relation (P s).integral⟩

theorem independence (P : ∀ s : Weight.Newform r, PlaneInput s) (hd : degreeInput P)
    [NeZero N] : AlgebraicIndependent piField (ratio (planes P) (N := N)) := by
  let X : TwistClass r N → PairMatrix := fun j => (P (representative j)).X
  let C := fun i : TwistClass r N => (P (representative i)).C
  have hr := hd (representative (r := r) (N := N)) representative_noncm
    (fun _ _ => representatives_apart)
  have hx (i : TwistClass r N) : tauLine ^ (r+1) * det i (entries X) ∈ algs := by
    rw [det_entries]
    exact (P (representative i)).determinant
  have ht (i : TwistClass r N) : ∃ c : ℂ, other i (entries X) +
      ratio (planes P) i • hol i (entries X) = c • betti (C i) (hol i (entries X)) :=
    (P (representative i)).direction
  exact restrict_independence (pi_le rfl) (direction_slopes (w := fun _ => r+1)
    C tau_ne (det_entries_ne X) hx hr.ge ht).2

end Headline
end MockCoefficients
