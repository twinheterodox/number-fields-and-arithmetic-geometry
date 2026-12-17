module

public import MockCoefficients.OldWeak

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Arithmetic

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open UpperHalfPlane ModularForm CongruenceSubgroup MatrixGroups LaurentSeries
open scoped Classical ModularForm Modular Manifold
open Arcs
variable {N : ℕ} [NeZero N] {k : ℤ} {f g : ℍ → ℂ}

open Jet Coordinates Eigenforms
variable {r : ℕ} {L d : ℕ}

omit [NeZero N] in
theorem class_oldFunction (hd : 0 < d) (hn : L*d ∣ N) (r : ℕ) (g : ℍ → ℂ) :
    classAt (Gamma1 N) r (oldFunction hd g) =
      oldClass hd hn r (classAt (Gamma1 L) r g) := by
  rw [oldFunction_eq,classAt_restrict,← old_hol hd hn]
  rfl

theorem eigenBasis_class (i : Copy r N) :
    positiveClass N r (eigenBasis N r i) =
      oldClass i.pos i.dvd r (classAt (Gamma1 i.f.level) r i.f) := by
  rw [positiveClass_eq (copy_dilate i),← old_hol i.pos i.dvd]
  rfl

theorem shadowBasis_class (i : Copy r N) :
    negativeClass N r (shadowBasis N r i) =
      oldClass i.pos i.dvd r (antiClass (Gamma1 i.f.level) r ((i.f.bar : ℍ → ℂ) ∘ ofComplex)) := by
  rw [negativeClass_eq (shadow_dilate i),← old_anti i.pos i.dvd]

theorem eigen_reflection (i : Copy r N) :
    (reflection N).pullClass r (positiveClass N r (eigenBasis N r i)) =
      ((-1 : ℂ)^(r+1)) • negativeClass N r (shadowBasis N r i) := by
  rw [negativeClass_eq (shadow_sharp i)]
  exact reflection_hol _ _ _

/-- The remaining comparison at primitive level. The same slope and
normalization then apply to every shift at every higher level. -/
structure PrimitivePlane (u : Modular.Weight.Newform r) where
  v : ℍ → ℂ
  β : ℂ
  t : ℂ
  essential : Essential u.level ((r+2:ℕ):ℤ) v
  algebraic : ∀ i, rows u.level v i ∈ algs
  nonzero : t ≠ 0
  relation : classAt (Gamma1 u.level) r v + β • classAt (Gamma1 u.level) r u =
    t • antiClass (Gamma1 u.level) r ((u.bar : ℍ → ℂ) ∘ ofComplex)

variable (P : ∀ u : Modular.Weight.Newform r, PrimitivePlane u)

theorem copies_lines : AntiLines (eigenBasis N r) (shadowBasis N r)
    (fun i => classAt (Gamma1 N) r (oldFunction i.pos (P i.f).v))
    (fun i => (P i.f).β) (fun i => (P i.f).t) := by
  intro i
  refine ⟨(P i.f).nonzero,?_⟩
  beta_reduce
  rw [class_oldFunction i.pos i.dvd,eigenBasis_class,shadowBasis_class]
  simpa only [map_add,map_smul] using congrArg (oldClass i.pos i.dvd r) (P i.f).relation

def primitiveData (N : ℕ) [NeZero N] : PlaneData (Copy r N) N r where
  u := eigenBasis N r
  s := shadowBasis N r
  v i := oldFunction i.pos (P i.f).v
  β i := (P i.f).β
  t i := (P i.f).t
  hol := eigenBasis_algebraic
  second i := (P i.f).essential.old i.pos i.dvd
  alg i := (P i.f).essential.old_alg i.pos i.dvd (P i.f).algebraic
  lines := copies_lines P
end Arithmetic
end MockCoefficients
