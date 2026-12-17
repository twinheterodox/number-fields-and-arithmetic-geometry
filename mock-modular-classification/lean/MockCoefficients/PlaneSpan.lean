module

public import MockCoefficients.CorrectionFormula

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
variable {ι : Type} [Fintype ι] {u s : Module.Basis ι ℂ (CuspSpace M r)}
  {v : ι → Coh M r} {β t : ι → ℂ}

theorem AntiLines.decompose (h : AntiLines u s v β t) (a b : ι → ℂ) :
    (∑ i, (a i • positiveClass M r (u i) + b i • v i)) =
    positiveClass M r (∑ i, (a i - b i * β i) • u i) +
      negativeClass M r (∑ i, conj (b i * t i) • s i) := by
  rw [map_sum,map_sum,← sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  rw [map_smul,map_smulₛₗ,starRingEnd_self_apply,mul_smul,← (h i).2,smul_add,
    sub_smul,mul_smul]
  abel

theorem AntiLines.independent [NeZero M] (h : AntiLines u s v β t) :
    LinearIndependent ℂ (Sum.elim (fun i => positiveClass M r (u i)) v) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,← sum_add_distrib] at ha
  rw [h.decompose] at ha
  obtain ⟨hx,hy⟩ := cusp_direct ha
  have hb (i : ι) : a (.inr i) = 0 := by
    have he := Fintype.linearIndependent_iff.mp s.linearIndependent _ hy i
    simpa [(h i).1] using he
  rintro (i|i)
  · simpa [hb] using Fintype.linearIndependent_iff.mp u.linearIndependent _ hx i
  · exact hb i

theorem AntiLines.span_pair (h : AntiLines u s v β t) (g g' : CuspSpace M r) :
    ∃ a b : ι → ℂ, positiveClass M r g + negativeClass M r g' =
      ∑ i, (a i • positiveClass M r (u i) + b i • v i) := by
  let b (i : ι) := conj (s.repr g' i) / t i
  have hb (i) : conj (b i * t i) = s.repr g' i := by
    unfold b
    rw [div_mul_cancel₀ _ (h i).1,starRingEnd_self_apply]
  refine ⟨fun i => u.repr g i + b i * β i,b,?_⟩
  rw [h.decompose]
  simp only [add_sub_cancel_right,hb,u.sum_repr,s.sum_repr]

theorem Maass.plane_expansion (hm : Maass M r F G)
    (hi : ∀ γ ∈ Gamma1 M, restrictH F ∣[-(r:ℤ)] γ = restrictH F)
    {B : ℍ → ℂ} {g : CuspSpace M r}
    (he : restrictH (bol r F) = B + (g : ℍ → ℂ)) (h : AntiLines u s v β t) :
    ∃ μ l : ι → ℂ, classAt (Gamma1 M) r B =
      ∑ i, (μ i • positiveClass M r (u i) + l i • v i) := by
  obtain ⟨g',hg'⟩ := Arithmetic.shadow_at_gamma1 hm hi
  obtain ⟨a,b,hb⟩ := h.span_pair (-g) (conj (comparisonScalar r) • g')
  refine ⟨a,b,?_⟩
  have hx : classAt (Gamma1 M) r B + positiveClass M r g =
      comparisonScalar r • negativeClass M r g' := by
    rw [negativeClass_eq hg'.symm]
    exact (hm.split_class hi he).1
  rw [← hb,map_neg,map_smulₛₗ,starRingEnd_self_apply,← hx]
  abel

end Jet
end MockCoefficients
