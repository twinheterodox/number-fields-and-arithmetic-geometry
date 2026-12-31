module

public import Integrands.Definitions

@[expose] public section
noncomputable section
namespace Integrands
open MeasureTheory Real Set Submodule MvPolynomial

def rad (u : ℝ) := (u^2+(1-u)^2)*(2*u^2+3*(1-u)^2)

theorem rad_pos (u : ℝ) : 0 < rad u := by
  unfold rad
  apply mul_pos
  · nlinarith [sq_nonneg (2*u-1)]
  · nlinarith [sq_nonneg (2*u-1),sq_nonneg (1-u)]

theorem height (y u : ℝ) : y = 2 / √(rad u) ↔ 0 ≤ y ∧
    y^2 * rad u - 4 ≤ 0 ∧ 0 ≤ y^2 * rad u - 4 := by
  have h := sqrt_pos.2 (rad_pos u)
  rw [← le_antisymm_iff,sub_eq_zero,eq_div_iff h.ne']
  constructor
  · intro e
    refine ⟨nonneg_of_mul_nonneg_left (by rw [e]; norm_num) h,?_⟩
    have z := congrArg (fun v : ℝ => v^2) e
    simpa only [mul_pow,sq_sqrt (rad_pos u).le,show (2:ℝ)^2=4 by norm_num] using z
  · rintro ⟨hy,he⟩
    apply (sq_eq_sq₀ (mul_nonneg hy h.le) (by norm_num)).mp
    rw [mul_pow,sq_sqrt (rad_pos u).le,he]
    norm_num

theorem area_mem : area ∈ S 1 := by
  let D := {x : Space 1 | x 0 ∈ Icc (0:ℝ) 1}
  let g := fun u : ℝ => 2 / √(rad u)
  have hg : Continuous g :=
    continuous_const.div (by unfold rad; fun_prop) fun u => (sqrt_pos.2 (rad_pos u)).ne'
  apply Submodule.subset_span
  refine ⟨D,fun x => g (x 0),?_,?_,?_,?_⟩
  · refine ⟨2,![-X 0,X 0-1],fun a => a 0 ∧ a 1,fun x => ?_⟩
    simp [D]
  · let p : MvPolynomial (Fin 2) (algebraicClosure ℚ ℝ) :=
      X 0 ^ 2 * ((X 1 ^ 2 + (1-X 1)^2)*(2*X 1^2+3*(1-X 1)^2))-4
    refine ⟨5,![-X 1,X 1-1,-X 0,p,-p],fun a =>
      (a 0 ∧ a 1) ∧ a 2 ∧ a 3 ∧ a 4,fun x => ?_⟩
    change (x 1 ∈ Icc (0:ℝ) 1 ∧ x 0 = 2 / √(rad (x 1))) ↔ _
    rw [height]
    simp [p,rad]
  · have hc : IsCompact D := by
      have e : D = Icc (0 : Space 1) 1 := by
        ext x
        simp [D,Pi.le_def,Fin.forall_fin_one]
      rw [e]
      exact isCompact_Icc
    exact (hg.comp (continuous_apply 0)).continuousOn.integrableOn_compact hc
  · exact congrArg Complex.ofReal ((volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding g (Icc (0:ℝ) 1)).symm

theorem powers_mem (prod : ∀ d e z w, z ∈ S d → w ∈ S e → z*w ∈ S (d+e))
    (q : ℕ) (hq : 1 ≤ q) : area^q ∈ S q := by
  induction q, hq using Nat.le_induction with
  | base => simpa using area_mem
  | succ q _ ih => rw [pow_succ]; exact prod q 1 _ _ ih area_mem

end Integrands
