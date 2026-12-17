module

public import MockCoefficients.NewBasis
public import MockCoefficients.ClassRank
public import MockCoefficients.Oldforms
public import MockCoefficients.OldLines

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
variable {r : ℕ}

def eigenBasis (N r : ℕ) [NeZero N] : Module.Basis (Copy r N) ℂ (CuspSpace N r) :=
  newBasis r N

def shadowBasis (N r : ℕ) [NeZero N] : Module.Basis (Copy r N) ℂ (CuspSpace N r) :=
  (eigenBasis N r).reindex (Copy.barEquiv r N)

theorem eigenBasis_apply (i : Copy r N) :
    (eigenBasis N r i : ℍ → ℂ) = i.liftForm := by
  exact congrArg (fun g : Modular.Weight.Forms r N => (g : ℍ → ℂ)) (newBasis_apply i)

theorem shadowBasis_apply (i : Copy r N) :
    (shadowBasis N r i : ℍ → ℂ) = i.bar.liftForm := by
  rw [shadowBasis,Module.Basis.reindex_apply]
  exact eigenBasis_apply i.bar

theorem eigenBasis_rows (i : Copy r N) (n : ℕ) :
    cuspRows N r (eigenBasis N r i) n =
      Density.dilate (coeffs i.f) i.d (n+1) := by
  change Modular.coeff (eigenBasis N r i) (n+1) = _
  rw [eigenBasis_apply,i.fourier]
  rfl

theorem eigenBasis_algebraic (i : Copy r N) (n : ℕ) :
    cuspRows N r (eigenBasis N r i) n ∈ algs := by
  change Modular.coeff (eigenBasis N r i) (n+1) ∈ _
  rw [eigenBasis_apply]
  exact mem_algebraicClosure_iff.mpr (i.algebraic _)

theorem copy_dilate (i : Copy r N) :
    restrictH (dilate i.d ((i.f : ℍ → ℂ) ∘ ofComplex)) =
      (eigenBasis N r i : ℍ → ℂ) := by
  rw [eigenBasis_apply]
  funext z
  rw [i.eval]
  change i.f (ofComplex (i.d * (z:ℂ))) = _
  rw [← Modular.smul_V i.pos]
  simp

theorem shadow_dilate (i : Copy r N) :
    restrictH (dilate i.d ((i.f.bar : ℍ → ℂ) ∘ ofComplex)) =
      (shadowBasis N r i : ℍ → ℂ) := by
  rw [shadowBasis_apply,← eigenBasis_apply]
  exact copy_dilate i.bar

theorem shadow_sharp (i : Copy r N) :
    restrictH (sharp ((eigenBasis N r i : ℍ → ℂ) ∘ ofComplex)) =
      (shadowBasis N r i : ℍ → ℂ) := by
  rw [eigenBasis_apply,shadowBasis_apply]
  funext z
  let u : ℍ := ⟨-starRingEnd ℂ (z:ℂ),by simp [z.im_pos]⟩
  change starRingEnd ℂ (i.liftForm (ofComplex (u:ℂ))) = i.bar.liftForm z
  rw [ofComplex_apply, i.eval, i.bar.eval]
  symm
  apply Modular.Weight.Newform.bar_apply
  rw [Modular.smul_V i.bar.pos, Modular.smul_V i.pos]
  change (i.d:ℂ) * (z:ℂ) = -starRingEnd ℂ ((i.d:ℂ) * -starRingEnd ℂ (z:ℂ))
  simp
end Arithmetic
end MockCoefficients
