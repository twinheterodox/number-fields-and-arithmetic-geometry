module

public import OnoSums.Separation

@[expose] public section
noncomputable section
namespace OnoSums

open IntermediateField

variable {I : Type} [Fintype I]

/-- Evaluation of a Fourier row of the cusp basis on a complex column. -/
def row (u : I → A) (v : I → ℂ) : ℂ := ∑ i, (u i : ℂ) * v i

def readMap (v : I → ℂ) : (I → A) →ₗ[A] ℂ where
  toFun u := row u v
  map_add' u w := by simp [row,add_mul,Finset.sum_add_distrib]
  map_smul' c u := by
    change row (c • u) v = (c : ℂ) * row u v
    simp [row,Finset.mul_sum,mul_assoc]

/-- The sequence is not the expansion of a cusp form. -/
def Outside (u : ℕ+ → I → A) (b : ℕ+ → A) :=
  ∀ f : (I → A) →ₗ[A] A, ¬ ∀ n, f (u n) = b n

theorem alg_mem (E : IntermediateField A ℂ) (z : A) : (z : ℂ) ∈ E :=
  E.algebraMap_mem z

theorem row_mem {E : IntermediateField A ℂ} (u : I → A) {v : I → ℂ}
    (hv : ∀ i, v i ∈ E) : row u v ∈ E :=
  E.sum_mem fun i _ => E.mul_mem (alg_mem E _) (hv i)

theorem read_columns {E : IntermediateField A ℂ} {u : ℕ+ → I → A}
    (hu : Separates u) {v : I → ℂ} (hv : ∀ n, row (u n) v ∈ E) (i : I) : v i ∈ E := by
  classical
  let W := E.toSubalgebra.toSubmodule.comap (readMap v)
  have hw (n) : u n ∈ W := hv n
  have hm : Pi.single i (1:A) ∈ W := by
    by_contra h
    obtain ⟨f,hf,he⟩ := Submodule.exists_le_ker_of_notMem h
    exact hf (by rw [hu f (fun n => he (hw n))]; rfl)
  change row (Pi.single i (1:A)) v ∈ E at hm
  unfold row at hm
  rw [Finset.sum_eq_single i] at hm
  · simpa using hm
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

/-- Isolate the extra coordinate without choosing a Fourier cutoff. The
kernel argument takes place in a finite-dimensional space over A. -/
theorem read_extra {E : IntermediateField A ℂ} {u : ℕ+ → I → A} {b : ℕ+ → A}
    (hb : Outside u b) {v : I → ℂ} {z : ℂ}
    (hv : ∀ n, (b n : ℂ) * z + row (u n) v ∈ E) : z ∈ E := by
  let g : (A × (I → A)) →ₗ[A] ℂ :=
    (LinearMap.fst A A (I → A)).smulRight z +
      (readMap v).comp (LinearMap.snd A A (I → A))
  let W := E.toSubalgebra.toSubmodule.comap g
  have hw (n) : (b n,u n) ∈ W := hv n
  have hm : ((1:A),(0:I → A)) ∈ W := by
    by_contra h
    obtain ⟨f,hf,he⟩ := Submodule.exists_le_ker_of_notMem h
    apply hb ((- (f (1,0))⁻¹) • (f.comp (LinearMap.inr A A (I → A))))
    intro n
    change -(f (1,0))⁻¹ * f (0,u n) = b n
    have hz : f (b n,u n) = 0 := he (hw n)
    rw [show (b n,u n) = b n • ((1:A),(0:I → A)) + (0,u n) by simp,
      map_add,map_smul,smul_eq_mul] at hz
    rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hz)]
    field_simp
  change ((1:A) : ℂ) * z + row 0 v ∈ E at hm
  simpa [row] using hm

end OnoSums
