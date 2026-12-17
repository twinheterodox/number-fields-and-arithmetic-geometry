module

public import MockCoefficients.Separation

@[expose] public section
noncomputable section
namespace MockCoefficients
open Function


namespace Arcs
open Complex Filter MeasureTheory Set
open UpperHalfPlane hiding I
open scoped Matrix Modular MatrixGroups ModularForm Topology Classical

open scoped Manifold

namespace Family
open Density
variable {ι : Type} [Fintype ι] {Γ : Subgroup Change} {k : ℕ}
    (V : Family ι Γ k) {K : IntermediateField ℚ ℂ}

def localCoeff (c : ι → ℂ) (g : Change) (l : ℕ) :=
  entry (V.width g) (V.depth g) (atCusp k (V.total c) g) l

def over (K : IntermediateField ℚ ℂ) : Prop :=
  ∀ g l i, V.localRow g l i ∈ K

theorem coefficients_over (hk : V.over K) {c : ι → ℂ} (hc : ∀ i, c i ∈ K) :
    ∀ g l, V.localCoeff c g l ∈ K := by
  intro g l
  rw [localCoeff,(V.localEntry c g l).2]
  exact K.sum_mem fun i _ => K.mul_mem (hk g l i) (hc i)

theorem positive_descent [Γ.FiniteIndex]
    (hi : LinearIndependent ℂ (fun i => restrictH (V.F i)))
    (hz : ∀ i, laurent (V.F i) V.d 0 = 0)
    (hk : V.over K) (hb : ∀ n i, V.positive n i ∈ K)
    {c : ι → ℂ} (ha : ∀ n, laurent (V.total c) V.d (n+1) ∈ K) :
    ∀ g l, V.localCoeff c g l ∈ K := by
  intro g l
  rw [localCoeff,(V.localEntry c g l).2]
  apply descend K V.positive hb (V.faithful hi hz) c _ _ (hk g l)
  intro n
  have h := ha n
  rw [(V.atInfinity c n).2] at h
  exact h

theorem retraction (K : IntermediateField ℚ ℂ) :
    ∃ f : Module.Dual K ℂ, ∀ x ∈ K, (f x : ℂ) = x := by
  obtain ⟨f,hf⟩ := (Algebra.linearMap K ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K ℂ).injective)
  exact ⟨f,fun x hx => congrArg K.val (DFunLike.congr_fun hf (⟨x,hx⟩ : K))⟩

/-- Split off a form over K with the same principal parts. A retraction
handles every cusp simultaneously, without choosing a list of cusp representatives. -/
theorem polar_lift (hk : V.over K)
    (hz : ∀ g i, V.localRow g (V.depth g) i = 0)
    {c : ι → ℂ} (hp : ∀ g l, l < V.depth g → V.localCoeff c g l ∈ K) :
    ∃ b : ι → ℂ, (∀ i, b i ∈ K) ∧ (∀ g l, V.localCoeff b g l ∈ K) ∧
      V.total (c-b) = V.total c - V.total b ∧
      ∀ g l, l ≤ V.depth g → V.localCoeff (c-b) g l = 0 := by
  obtain ⟨f,hf⟩ := retraction K
  let b (i : ι) := (f (c i) : ℂ)
  have hb : ∀ i, b i ∈ K := fun i => (f (c i)).property
  refine ⟨b,hb,V.coefficients_over hk hb,?_,?_⟩
  · simp [total,sub_smul,Finset.sum_sub_distrib]
  intro g l hl
  rw [localCoeff,(V.localEntry _ g l).2]
  rcases hl.eq_or_lt with rfl|hl
  · simp [row,hz]
  have he : row (V.localRow g l) b = row (V.localRow g l) c := by
    have h := hp g l hl
    rw [localCoeff,(V.localEntry c g l).2] at h
    exact (row_map f _ c (hk g l)).trans (hf _ h)
  simp only [row,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib] at *
  exact sub_eq_zero.mpr he.symm

end Family
end Arcs

end MockCoefficients
