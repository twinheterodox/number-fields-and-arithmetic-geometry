module

public import MockCoefficients.PlaneArithmetic
public import MockCoefficients.PlaneSpan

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


open Jet Coordinates
variable {r d : ℕ} {ι : Type} [Fintype ι] {K : IntermediateField ℚ ℂ}
  {F G : ℂ → ℂ}

structure PlaneData (ι : Type) (N r : ℕ) where
  u : Module.Basis ι ℂ (CuspSpace N r)
  s : Module.Basis ι ℂ (CuspSpace N r)
  v : ι → ℍ → ℂ
  β : ι → ℂ
  t : ι → ℂ
  hol : ∀ i n, cuspRows N r (u i) n ∈ algs
  second : ∀ i, Essential N ((r+2:ℕ):ℤ) (v i)
  alg : ∀ i n, rows N (v i) n ∈ algs
  lines : AntiLines u s (fun i => classAt (Gamma1 N) r (v i)) β t

variable (D : PlaneData ι N r)

def PlaneData.vector : ι ⊕ ι → ℍ → ℂ :=
  Sum.elim (fun i => D.u i) D.v

omit [Fintype ι] in
theorem PlaneData.essential (j : ι ⊕ ι) :
    Essential N ((r+2:ℕ):ℤ) (D.vector j) := by
  cases j with
  | inl i => exact cusp_essential (D.u i)
  | inr i => exact D.second i

omit [Fintype ι] in
theorem PlaneData.algebraic (j : ι ⊕ ι) (n : ℤ) : rows N (D.vector j) n ∈ algs := by
  cases j with
  | inl i => exact allOver_rows_level (cusp_essential (D.u i)) (cusp_allOver _ (D.hol i)) n
  | inr i => exact D.alg i n

theorem PlaneData.descend (hf : Essential N ((r+2:ℕ):ℤ) f)
    (hh : AllOver K N (r+2) f) (hk : algs ≤ K) {μ l : ι → ℂ}
    (he : classAt (Gamma1 N) r f = ∑ i, (μ i • positiveClass N r (D.u i) +
      l i • classAt (Gamma1 N) r (D.v i))) : ∀ i, μ i ∈ K ∧ l i ∈ K := by
  have hi : LinearIndependent ℂ (fun j => classAt (Gamma1 N) r (D.vector j)) := by
    convert D.lines.independent using 1
    funext j
    cases j <;> rfl
  have hv : classAt (Gamma1 N) r f = ∑ j, Sum.elim μ l j • classAt (Gamma1 N) r (D.vector j) := by
    rw [Fintype.sum_sum_type,← Finset.sum_add_distrib]
    exact he
  have h := hf.descend_class D.essential (allOver_rows_level hf hh)
    (fun j n => hk (D.algebraic j n)) hi hv
  exact fun i => ⟨h (.inl i),h (.inr i)⟩

/-- The entire coefficient formula and its support at period one.
Only data common to the level enter the choice of planes. -/
theorem PlaneData.expansion (hm : Maass N r F G)
    (hi : ∀ γ ∈ Gamma1 N, restrictH F ∣[-(r:ℤ)] γ = restrictH F)
    (c : CuspData 1 d F G) :
    ∃ (b : ℍ → ℂ) (μ l : ι → ℂ),
      Essential N ((r+2:ℕ):ℤ) b ∧
      AllOver (polarField (-(r:ℤ)) (restrictH F)) N (r+2) b ∧
      (∀ i, μ i ∈ polarField (-(r:ℤ)) (restrictH F) ∧
        l i ∈ polarField (-(r:ℤ)) (restrictH F)) ∧
      restrictH (bol r F) = b + (cuspCorrection D.u μ l D.β : ℍ → ℂ) ∧
      restrictH G = (cuspShadowSum D.s l D.t : ℍ → ℂ) ∧
      (∀ i, shadowCoordinate r l D.t i ≠ 0 ↔ l i ≠ 0) ∧
      (∀ n, MockCoefficients.weight r n * sequence 1 d r F G n =
        rows 1 b (n+1) + ∑ i, (l i * D.β i - μ i) * cuspRows N r (D.u i) n) := by
  obtain ⟨b,g,hb,ha,he,_⟩ := split_at_poles hm hi c
  obtain ⟨μ,l,hl⟩ := hm.plane_expansion hi he D.lines
  obtain ⟨hc,hs,ht⟩ := hm.correction_and_shadow hi he D.lines hl
  exact ⟨b,μ,l,hb,ha,D.descend hb ha (le_polar _ _) hl,by rw [← hc,he],hs,ht,
    coefficient_formula hm hi c he hb D.lines hl⟩

end Arithmetic
end MockCoefficients
