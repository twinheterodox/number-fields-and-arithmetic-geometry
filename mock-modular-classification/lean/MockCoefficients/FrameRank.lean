module

public import MockCoefficients.FrameRows
public import MockCoefficients.WronskianAnalytic

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Arcs Jet Monodromy Minors UpperHalfPlane PowerSeries Module
variable {w Y : ℕ} {I J : Type} [Fintype I] [Fintype J]

def Represents (w : ℕ) (d : ℕ) (f : PowerSeries ℂ) (F : ℍ → ℂ) :=
  Expands (RingHom.id ℂ) (commonParam w) f (fun z => commonParam w z ^ d * F z)

theorem series_zero (hw : 0 < w) {f : PowerSeries ℂ}
    (h : ∀ z : ℍ, HasSum (fun n => coeff n f * commonParam w z ^ n) 0) :
    f = 0 := by
  have ha : FourierAt (2*(w:ℝ)) 0 0 (fun n => coeff n f) :=
    ⟨by positivity,fun z hz => by simpa [commonParam] using h ⟨z,hz⟩⟩
  have hb : FourierAt (2*(w:ℝ)) 0 0 (fun _ => 0) :=
    ⟨by positivity,fun z _ => by simp⟩
  ext n
  rw [← ha.coeff n,hb.coeff n,map_zero]

theorem cut_relation (hw : 0 < w) {E : PowerSeries ℂ} (hE : E ≠ 0)
    {P : I → PowerSeries ℂ} {F : I → ℍ → ℂ} {d : ℕ}
    (he : ∀ i, Represents w d (E*P i) (F i))
    {c : I → ℂ} (hc : ∑ i, c i • F i = 0) :
    ∑ i, c i • (cut Y (P i)) = 0 := by
  have hh : ∑ i, c i • P i = 0 := by
    apply mul_left_cancel₀ hE
    rw [mul_zero,mul_sum]
    simp_rw [mul_smul_comm]
    apply series_zero hw
    intro z
    have h := hasSum_sum (s := univ) (fun i _ => (he i z).mul_left (c i))
    have hz := congrFun hc z
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hz
    simp only [RingHom.id_apply,mul_left_comm (c _) (commonParam w z ^ d),
      ← Finset.mul_sum,hz,mul_zero] at h
    simpa only [map_sum,map_smul,smul_eq_mul,Finset.sum_mul,mul_assoc] using h
  funext n
  simpa only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,cut,map_zero,Pi.zero_apply]
    using congrArg (PowerSeries.coeff n.val) hh

theorem rank_bound (hw : 0 < w) {E : PowerSeries ℂ} (hE : E ≠ 0)
    {P : I → PowerSeries ℂ} {F : I → ℍ → ℂ} {d : ℕ}
    (he : ∀ i, Represents w d (E*P i) (F i))
    (grid : J → ℍ → ℂ) (h : ∀ i, F i ∈ Submodule.span ℂ (Set.range grid)) :
    finrank ℂ (rowSpan Y P) ≤ Fintype.card J := by
  obtain ⟨T,a,ha,hs,hl⟩ := exists_linearIndependent' ℂ (cut Y ∘ P)
  let : Fintype T := Fintype.ofInjective a ha
  have hi : LinearIndependent ℂ (F ∘ a) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    exact Fintype.linearIndependent_iff.mp hl c
      (cut_relation hw hE (P := P ∘ a) (F := F ∘ a) (fun t => he (a t)) hc) i
  have ht : Submodule.span ℂ (Set.range (F ∘ a)) ≤ Submodule.span ℂ (Set.range grid) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h _
  rw [rowSpan,← hs,finrank_span_eq_card hl,← finrank_span_eq_card hi]
  have := Module.Finite.span_of_finite ℂ (Set.finite_range grid)
  exact (Submodule.finrank_mono ht).trans (finrank_range_le_card grid)

end FrameSpan
end MockCoefficients
