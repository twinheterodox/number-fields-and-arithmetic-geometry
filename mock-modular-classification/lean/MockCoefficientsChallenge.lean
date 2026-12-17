-- The newform and Laurent series definitions are adapted from openai/math
-- under Apache-2.0. See PROVENANCE.md and LICENSE.
module

public import Mathlib.NumberTheory.ModularForms.Petersson
public import Mathlib.NumberTheory.ModularForms.NormTrace
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Algebraic coefficients of mock modular forms of nonpositive integral weight

This selection covers the four claims in the abstract, with the qualifications below. The denominator
theorem has no external comparison or sieve hypotheses. Classification,
rank and density are conditional on the stated period and self-twist inputs.
Density also uses the convergence of the reciprocal sum for zero primes.

We use complex-valued functions on ℂ whose values outside the upper half-plane
are immaterial. The pole order d clears the expansion at infinity of width w.
Index n of positivePart denotes the original Fourier index. Index i of sequence
denotes the coefficient at i+1.
-/

@[expose] public section
noncomputable section
open scoped Classical ComplexConjugate ContDiff Matrix MatrixGroups Modular ModularForm Manifold
open Finset Filter Function CongruenceSubgroup ModularForm
open UpperHalfPlane hiding I

namespace MockCoefficients

theorem numeralTwo : Nat.AtLeastTwo 2 := by infer_instance
theorem matrixSize : @NeZero ℕ Zero.ofOfNat0 2 := by infer_instance

end MockCoefficients

-- Use the normed-field instance from the Fourier analysis imports.
-- The polynomial section and comparison differential use the C*-algebra instance.
section Fourier
attribute [local instance 2000] NormedField.toNormedCommRing
namespace MockCoefficients
namespace Arcs
open Complex

abbrev Change := SL(2, ℤ)

def restrictH (H : ℂ → ℂ) (z : ℍ) := H z

def clear (w : ℝ) (d : ℕ) (f : ℍ → ℂ) (z : ℍ) := Periodic.qParam w z ^ d * f z

def entry (w : ℝ) (d : ℕ) (f : ℍ → ℂ) (n : ℕ) := (qExpansion w (clear w d f)).coeff n

end Arcs
open Arcs

namespace Coordinates
open Complex

def exponential (r : ℚ) (z : ℍ) := Complex.exp (-2 * Real.pi * I * r * (z:ℂ))

inductive Over (K : IntermediateField ℚ ℂ) : (ℍ → ℂ) → Prop
| bounded {f} : IsBoundedAtImInfty f → Over K f
| term {r : ℚ} : 0 < r → Over K (exponential r)
| add {f g} : Over K f → Over K g → Over K (f+g)
| smul {c : ℂ} {f} : c ∈ K → Over K f → Over K (c • f)

def Polar (K : IntermediateField ℚ ℂ) (k : ℤ) (F : ℍ → ℂ) :=
  ∀ s : Change, Over K (F ∣[k] s)

end Coordinates

namespace Projection
open Complex

def anti (F : ℂ → ℂ) (z : ℂ) := fderiv ℝ F z 1 + I * fderiv ℝ F z I

def xi (s : ℕ) (F : ℂ → ℂ) (z : ℂ) := I * ((z.im:ℂ) ^ s)⁻¹ * conj (anti F z)

end Projection
namespace Jet
open Complex Projection Coordinates

def upper := {z : ℂ | 0 < z.im}

structure WithShadow (r : ℕ) (F G : ℂ → ℂ) : Prop where
  smooth : ∀ z ∈ upper, ContDiffAt ℝ ∞ F z
  holo : ∀ z ∈ upper, DifferentiableAt ℂ G z
  shadow : ∀ z ∈ upper, xi r F z = G z

structure Maass (M r : ℕ) (F G : ℂ → ℂ) : Prop extends WithShadow r F G where
  level : 0 < M
  invariant : ∀ g ∈ CongruenceSubgroup.Gamma M, restrictH F ∣[-(r:ℤ)] g = restrictH F
  growth : Polar ⊤ (-(r:ℤ)) (restrictH F)
  vanishes : ∀ g : Change, IsZeroAtImInfty (restrictH G ∣[((r+2:ℕ):ℤ)] g)

structure CuspData (w : ℝ) (d : ℕ) (F G : ℂ → ℂ) : Prop where
  width : 0 < w
  per : ∀ u ∈ upper, F (u+w) = F u
  bound : IsBoundedAtImInfty (clear w d (restrictH F))
  zero : IsZeroAtImInfty (restrictH G)

def shadowCoeff (w : ℝ) (G : ℂ → ℂ) (n : ℕ) :=
  (qExpansion w (restrictH G)).coeff n

/- The nonholomorphic part is obtained by integrating the shadow. -/

attribute [local instance 2000] MockCoefficients.numeralTwo in
def scale := 2 * Real.pi * I

def frequency (w : ℝ) (n : ℕ) : ℂ := scale / w * n

def integralCoeff (w : ℝ) (a : ℕ → ℂ) (n : ℕ) := a n / frequency w n

def primitive (w : ℝ) (a : ℕ → ℂ) (z : ℂ) :=
  ∑' n, integralCoeff w a n * Periodic.qParam w z ^ n

def delta (u : ℂ) := u - conj u

def factor (G : ℂ → ℂ) (r : ℕ) (u : ℂ) := delta u ^ r * conj (G u)

attribute [local instance 2000] MockCoefficients.numeralTwo in
def amp (r : ℕ) := I / 2 / (2*I)^r

def antiIntegral (w : ℝ) : ℕ → (ℕ → ℂ) → ℂ → ℂ
  | 0, a => factor (primitive w a) 0
  | r+1, a => factor (primitive w a) (r+1) +
      (fun u => ((r+1:ℕ):ℂ) * antiIntegral w r (integralCoeff w a) u)

def correction (w : ℝ) (r : ℕ) (a : ℕ → ℂ) (u : ℂ) :=
  amp r * antiIntegral w r a u

def plus (w : ℝ) (r : ℕ) (F G : ℂ → ℂ) :=
  F - correction w r (shadowCoeff w G)

def coeff (w : ℝ) (d r : ℕ) (F G : ℂ → ℂ) :=
  entry w d (restrictH (plus w r F G))

end Jet
open Jet

namespace Arithmetic

abbrev algs := algebraicClosure ℚ ℂ

def positivePart (w d r : ℕ) (F G : ℂ → ℂ) (n : ℕ) := coeff w d r F G (n+d)

def sequence (w d r : ℕ) (F G : ℂ → ℂ) (i : ℕ) :=
  positivePart w d r F G (i+1)

def newShadow (M r : ℕ) (G : ℂ → ℂ) (z : ℂ) := (M:ℂ)^(r+1) * G (M*z)

end Arithmetic
open Arithmetic

namespace Denom

def Clears (a : ℕ → ℂ) (X D : ℕ) : Prop :=
  0 < D ∧ ∀ n ∈ Icc 1 X, IsIntegral ℤ ((D : ℂ) * a n)

def least (a : ℕ → ℂ) (X : ℕ) : ℕ :=
  if h : ∃ D, Clears a X D then Nat.find h else 0

end Denom

namespace FrameSpan
open Real (log)
variable {M w d r : ℕ} {F G : ℂ → ℂ}

/-- Every cutoff has a least positive common denominator, and its
logarithm satisfies both eventual linear bounds for nonzero shadow. -/
theorem denominator_theorem (h : Maass M r F G) (c : CuspData w d F G)
    (ha : ∀ n : ℕ, 0 < n → positivePart w d r F G n ∈ algs)
    (hg : restrictH G ≠ 0) :
    let A := Denom.least (positivePart w d r F G)
    (∀ X : ℕ, IsLeast {D : ℕ | 0 < D ∧ ∀ n ∈ Icc 1 X,
      IsIntegral ℤ ((D:ℂ) * positivePart w d r F G n)} (A X)) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      c * X ≤ log (A X) ∧ log (A X) ≤ C * X := by
  sorry

end FrameSpan
end MockCoefficients

/-! ## Normalized newforms and weak comparison differentials -/

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

def coeff (f : ℍ → ℂ) (n : ℕ) : ℂ := (qExpansion 1 f).coeff n

abbrev G := GL (Fin 2) ℚ

abbrev toReal : G →* GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)

def gl (m : Matrix (Fin 2) (Fin 2) ℚ) : G :=
  if h : m.det ≠ 0 then Matrix.GeneralLinearGroup.mkOfDetNeZero m h else 1

def W (N : ℕ) : G := gl !![0, -1; N, 0]

def InvAt (k : ℤ) (Γ : Subgroup SL(2, ℤ)) (f : ℍ → ℂ) : Prop :=
  ∀ γ ∈ Γ, f ∣[k] γ = f

namespace Weight

abbrev wt (m : ℕ) : ℤ := (m : ℤ) + 2

abbrev Forms (m N : ℕ) := CuspForm (Gamma1 N) (wt m)

def fricke (m N : ℕ) (f : ℍ → ℂ) : ℍ → ℂ := f ∣[wt m] toReal (W N)

def TraceZero (m K : ℕ) (f : ℍ → ℂ) : Prop :=
  ∃ (r : ℕ) (_ : 0 < r) (γ : Fin r → SL(2, ℤ)), (∀ i, γ i ∈ Gamma1 K) ∧
    ∑ i, f ∣[wt m] γ i = 0

def IsNew (m N : ℕ) (f : ℍ → ℂ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ N →
    TraceZero m (N / p) f ∧ TraceZero m (N / p) (fricke m N f)

def HasCharacter (m : ℕ) {N : ℕ} (f : ℍ → ℂ) (ε : DirichletCharacter ℂ N) : Prop :=
  ∀ γ : SL(2, ℤ), γ ∈ Gamma0 N → f ∣[wt m] γ = ε (γ 1 1) • f

def Hecke (m : ℕ) {N : ℕ} (ε : DirichletCharacter ℂ N) (a : ℕ → ℂ) : Prop :=
  ∀ t n : ℕ, 0 < t → 0 < n → a t * a n =
    ∑ d ∈ (t.gcd n).divisors, (d : ℂ)^(m+1) * ε d * a (t / d * (n / d))

structure Newform (m : ℕ) where
  level : ℕ
  positive : 0 < level
  form : Forms m level
  eps : DirichletCharacter ℂ level
  normalized : coeff form 1 = 1
  diamond : HasCharacter m form eps
  hecke : Hecke m eps (coeff form)
  isNew : IsNew m level form

variable {m : ℕ}
namespace Newform

instance : CoeFun (Newform m) (fun _ => ℍ → ℂ) := ⟨fun f => f.form⟩

abbrev a (f : Newform m) : ℕ → ℂ := coeff f

end Newform
end Weight
end OAI.NumberTheory.Transcendence.MixedTate.Modular

namespace LaurentSeries

def HasSumAt (s : ℂ⸨X⸩) (z w : ℂ) : Prop :=
  HasSum (fun n : ℤ => s.coeff n * z ^ n) w

end LaurentSeries

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open LaurentSeries _root_.OAI.NumberTheory.Transcendence.MixedTate.Modular

def q (N : ℕ) (z : ℍ) : ℂ :=
  Periodic.qParam N z

def HasExpansion (N : ℕ) (f : ℍ → ℂ) (s : ℂ⸨X⸩) : Prop :=
  ∀ᶠ z in atImInfty, HasSumAt s (q N z) (f z)

def Expands (N : ℕ) (f : ℍ → ℂ) : Prop := ∃ s, HasExpansion N f s

def expansion (N : ℕ) (f : ℍ → ℂ) : ℂ⸨X⸩ :=
  Classical.epsilon (HasExpansion N f)

attribute [local instance 2000] InnerProductSpace.toNormedSpace in
structure Weak (N : ℕ) (k : ℤ) (f : ℍ → ℂ) : Prop where
  fixed : InvAt k Γ(N) f
  holo : MDiff f
  expansions (γ : SL(2, ℤ)) : Expands N (f ∣[k] γ)

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

namespace MockCoefficients
open Arcs Coordinates
namespace Arithmetic
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

def rows (N : ℕ) (f : ℍ → ℂ) : ℤ → ℂ := fun n => (expansion N f).coeff n

structure Essential (N : ℕ) (k : ℤ) (f : ℍ → ℂ) : Prop where
  weak : Weak N k f
  fixed : Modular.InvAt k (Gamma1 N) f
  constant : ∀ γ : SL(2, ℤ), rows N (f ∣[k] γ) 0 = 0

end Arithmetic
open Arithmetic

namespace Jet
open Polynomial

abbrev CuspSpace (M r : ℕ) := CuspForm (Gamma1 M) ((r+2:ℕ):ℤ)

def lin (a b z : ℂ) := a*z+b

def frac (a b c d z : ℂ) := lin a b z / lin c d z

attribute [local instance 2000] MockCoefficients.matrixSize in
def mob (g : Change) := frac (g 0 0) (g 0 1) (g 1 0) (g 1 1)

attribute [local instance 2000] MockCoefficients.matrixSize in
def den (g : Change) := lin (g 1 0) (g 1 1)

attribute [local instance 2100] CommCStarAlgebra.toNormedCommRing in
structure PolynomialSection (Γ : Subgroup Change) (r : ℕ) (S : ℂ → ℂ → ℂ) : Prop where
  poly : ∀ u ∈ upper, ∃ p : ℂ[X], p.natDegree ≤ r ∧ ∀ x, S x u = p.eval x
  diff : ∀ x, DifferentiableOn ℝ (S x) upper
  transform : ∀ γ ∈ Γ, ∀ z : ℍ, ∀ x : ℂ, den γ x ≠ 0 →
    den γ x ^ r * S (mob γ x) (γ • z : ℍ) = S x z

end Jet
open Jet

namespace Density

def Thin (T : Set ℕ) : Prop :=
  Summable (T.indicator fun d => (1 : ℝ) / d)

def count (P : ℕ → Prop) (X : ℕ) : ℝ :=
  ∑ i ∈ range X, if P (i+1) then (1 : ℝ) else 0

def along (q r : ℕ) (P : ℕ → Prop) (n : ℕ) := n ≡ r [MOD q] ∧ P n

def relativeFreq (q r : ℕ) (P : ℕ → Prop) (X : ℕ) : ℝ :=
  count (along q r P) X / count (fun n => n ≡ r [MOD q]) X

def transcends (a : ℕ → ℂ) (n : ℕ) := Transcendental ℚ (a (n-1))

end Density

open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
namespace Eigenforms
open Density
variable {r m : ℕ}

structure Copy (r N : ℕ) where
  f : Weight.Newform r
  d : ℕ
  dvd : f.level * d ∣ N

def TwistBy (s t : Weight.Newform r) (χ : DirichletCharacter ℂ m) : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime → t.a p = χ p * s.a p

def Twisted (s t : Weight.Newform r) : Prop :=
  ∃ m : ℕ, NeZero m ∧ ∃ χ : DirichletCharacter ℂ m, TwistBy s t χ

def SelfCM (s : Weight.Newform r) : Prop :=
  ∃ m : ℕ, NeZero m ∧ ∃ χ : DirichletCharacter ℂ m, χ ≠ 1 ∧ TwistBy s s χ

def CM (s : Weight.Newform r) : Prop :=
  ∃ m : ℕ, NeZero m ∧ ∃ χ : DirichletCharacter ℂ m,
    χ ^ 2 = 1 ∧ χ (-1) ≠ 1 ∧ TwistBy s s χ

def primeZeros (r : ℕ) : Prop :=
  ∀ s : Weight.Newform r, ¬ CM s → Thin {p | Nat.Prime p ∧ s.a p = 0}

end Eigenforms

open IntermediateField
variable {K : IntermediateField ℚ ℂ}

abbrev Plane := ℂ × ℂ

def betti (C : K × K × K × K) (w : Plane) : Plane :=
  ((C.1 : ℂ) * w.1 + (C.2.1 : ℂ) * w.2, (C.2.2.1 : ℂ) * w.1 + (C.2.2.2 : ℂ) * w.2)

namespace Period
variable {ι : Type}

abbrev Vars (ι : Type) := Option (ι × Fin 2 × Fin 2)

abbrev Entries (ι : Type) := Vars ι → ℂ

attribute [local instance 2000] MockCoefficients.matrixSize in
def det (i : ι) (x : Entries ι) :=
  x (some (i,0,0)) * x (some (i,1,1)) - x (some (i,0,1)) * x (some (i,1,0))

attribute [local instance 2000] MockCoefficients.matrixSize in
def hol (i : ι) (x : Entries ι) : Plane :=
  (x (some (i,1,1)) / det i x, -x (some (i,1,0)) / det i x)

attribute [local instance 2000] MockCoefficients.matrixSize in
def other (i : ι) (x : Entries ι) : Plane :=
  (-x (some (i,0,1)) / det i x, x (some (i,0,0)) / det i x)

abbrev PairMatrix := Matrix.GeneralLinearGroup (Fin 2) ℂ

attribute [local instance 2000] MockCoefficients.numeralTwo in
abbrev tauLine : ℂ := 2 * Real.pi * Complex.I

def piField := algs ⊔ adjoin ℚ ({(Real.pi : ℂ)} : Set ℂ)

def entries (P : ι → PairMatrix) : Entries ι
  | none => tauLine
  | some (i,j,k) => (P i).val j k

end Period
end MockCoefficients
end Fourier

namespace MockCoefficients
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
open Arcs Jet Coordinates Arithmetic IntermediateField
namespace Headline
open Eigenforms Period
variable {r M N w d : ℕ} {F G : ℂ → ℂ}

/-! A primitive period datum identifies the two directions by an exact
differential in the polynomial local system. The matrix X goes from Betti
to de Rham coordinates. The degree hypothesis concerns the matrices of
pairwise twist-inequivalent non-CM forms, including the Tate entry. -/

def realizes (s : Weight.Newform r) (v : ℍ → ℂ) (b t : ℂ) : Prop :=
  ∃ S, PolynomialSection (Gamma1 s.level) r S ∧
    ∀ x, ∀ z ∈ upper, ∀ u, fderiv ℝ (S x) z u =
      (v (ofComplex z) + b * s (ofComplex z)) * (x-z)^r * u -
      t * s (ofComplex (-conj z)) * (x-conj z)^r * conj u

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

def degreeInput (P : ∀ s : Weight.Newform r, PlaneInput s) : Prop :=
  ∀ {J : Type} [Finite J] (u : J → Weight.Newform r),
    (∀ j, ¬ CM (u j)) → (∀ i j, Twisted (u i) (u j) → i = j) →
    Algebra.trdeg algs (adjoin algs (Set.range (entries (fun j => (P (u j)).X)))) =
      1 + 3 * (Nat.card J : Cardinal)

def decomposition (M r : ℕ) (G : ℂ → ℂ) (g : CuspSpace (M^2) r)
    (B : Module.Basis (Copy r (M^2)) ℂ (CuspSpace (M^2) r)) : Prop :=
  restrictH (newShadow M r G) = (g : ℍ → ℂ) ∧
    ∀ i, ∀ z : ℍ, (B i) z = i.f (ofComplex (i.d * (z : ℂ)))

def represents {J : Type} (g : CuspSpace N r)
    (B : Module.Basis (Copy r N) ℂ (CuspSpace N r)) (u : J → Weight.Newform r) : Prop :=
  (∀ i, ¬ CM (u i)) ∧
  (∀ i j, Twisted (u i) (u j) → i = j) ∧
  (∀ j, ∃ i : Copy r N, Twisted i.f (u j) ∧ B.repr g i ≠ 0) ∧
  (∀ i, B.repr g i ≠ 0 → ¬ CM i.f → ∃ j, Twisted i.f (u j))

/-- Classification of all strictly positive coefficients, conditional on the comparison inputs. -/
theorem classify (P : ∀ s : Weight.Newform r, PlaneInput s) (hd : degreeInput P)
    (hs : ∀ s : Weight.Newform r, SelfCM s → CM s)
    (h : Maass M r F G) (c : CuspData w d F G) (hw : w ∣ M) :
    ∃ (g : CuspSpace (M^2) r) (B : Module.Basis (Copy r (M^2)) ℂ (CuspSpace (M^2) r)),
      decomposition M r G g B ∧
      ((∀ n : ℕ, 0 < n → positivePart w d r F G n ∈ algs) ↔
        Polar algs (-(r:ℤ)) (restrictH F) ∧ ∀ i, B.repr g i ≠ 0 → CM i.f) := by
  sorry

/-- Both transcendence degrees for algebraic polar terms, with explicit occupied classes. -/
theorem coefficient_rank (P : ∀ s : Weight.Newform r, PlaneInput s) (hd : degreeInput P)
    (hs : ∀ s : Weight.Newform r, SelfCM s → CM s)
    (h : Maass M r F G) (c : CuspData w d F G) (hw : w ∣ M)
    (hp : Polar algs (-(r:ℤ)) (restrictH F)) :
    let a := Arithmetic.sequence w d r F G
    ∃ (g : CuspSpace (M^2) r) (B : Module.Basis (Copy r (M^2)) ℂ (CuspSpace (M^2) r))
      (J : Type) (_ : Fintype J) (u : J → Weight.Newform r),
      decomposition M r G g B ∧ represents g B u ∧
      Algebra.trdeg algs (adjoin algs (Set.range a)) = (Fintype.card J : Cardinal) ∧
      Algebra.trdeg piField (adjoin piField (Set.range a)) = (Fintype.card J : Cardinal) := by
  sorry

/-- The progression dichotomy includes forms with transcendental polar terms. -/
theorem progression_density (P : ∀ s : Weight.Newform r, PlaneInput s) (hd : degreeInput P)
    (hs : ∀ s : Weight.Newform r, SelfCM s → CM s) (hz : primeZeros r)
    (h : Maass M r F G) (c : CuspData w d F G) {q : ℕ} (hq : 0 < q) (a : ℕ) :
    (∀ n : ℕ, 0 < n → n ≡ a [MOD q] → positivePart w d r F G n ∈ algs) ∨
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℕ in atTop,
        δ ≤ Density.relativeFreq q a (Density.transcends (Arithmetic.sequence w d r F G)) X := by
  sorry

end Headline
end MockCoefficients
