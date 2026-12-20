module

public import OnoSums.Cusps

@[expose] public section
noncomputable section
namespace OnoSums

open IntermediateField

abbrev piField := IntermediateField.adjoin A {tau}

variable {I J : Type} [Fintype I] [Fintype J]

theorem row_trans {x : I → ℂ} (h : AlgebraicIndependent piField x)
    {u : I → A} {i : I} (hi : u i ≠ 0) : Transcendental piField (row u x) := by
  classical
  let E := IntermediateField.adjoin piField (x '' {i}ᶜ)
  have ht : Transcendental E (x i) :=
    IntermediateField.transcendental_adjoin_iff.mpr (h.transcendental_adjoin (by simp))
  let F := algebraicClosure E ℂ
  have inc {z : ℂ} (hz : z ∈ E) : z ∈ F := F.algebraMap_mem (⟨z,hz⟩ : E)
  have alg (z : A) : (z : ℂ) ∈ F := inc (E.algebraMap_mem (⟨_,alg_mem piField z⟩ : piField))
  intro he
  have hr : row u x ∈ F := mem_algebraicClosure_iff.mpr
    (he.extendScalars (algebraMap piField E).injective)
  have hs : ∑ j ∈ Finset.univ.erase i, (u j : ℂ) * x j ∈ F := by
    apply F.sum_mem
    intro j hj
    apply F.mul_mem (alg _)
    exact inc (IntermediateField.subset_adjoin _ _ ⟨j,(Finset.mem_erase.mp hj).1,rfl⟩)
  have hm := F.div_mem (F.sub_mem hr hs) (alg (u i))
  have hn : (u i : ℂ) ≠ 0 := fun e => hi (Subtype.ext e)
  rw [row,← Finset.add_sum_erase _ _ (Finset.mem_univ i),add_sub_cancel_right,
    mul_div_cancel_left₀ _ hn] at hm
  exact ht (mem_algebraicClosure_iff.mp hm)

theorem affine_zero {x : I → ℂ} (h : AlgebraicIndependent piField x)
    (c : A) (u : I → A) :
    (c : ℂ) + row u x = 0 ↔ c = 0 ∧ ∀ i, u i = 0 := by
  have hz (hu : ∀ i, u i = 0) : row u x = 0 := by simp [row,hu]
  constructor
  · intro he
    have hu (i : I) : u i = 0 := by
      by_contra hn
      apply row_trans h hn
      rw [eq_neg_of_add_eq_zero_right he]
      exact isAlgebraic_algebraMap (⟨_,piField.neg_mem (alg_mem _ c)⟩ : piField)
    rw [hz hu,add_zero] at he
    exact ⟨Subtype.ext he,hu⟩
  · rintro ⟨rfl,hu⟩
    simp [hz hu]

def combine (w : I → A) (V : I → J → A) (j : J) : A :=
  ∑ i, w i * V i j

theorem row_combine (w : I → A) (V : I → J → A) (x : J → ℂ) :
    row (combine w V) x = row w (fun i => row (V i) x) := by
  simp only [row,combine,IntermediateField.coe_sum,IntermediateField.coe_mul,
    Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

end OnoSums
