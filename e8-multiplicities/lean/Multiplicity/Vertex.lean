module

public import Multiplicity.Action

@[expose] public section
noncomputable section
namespace Multiplicity
open Finset

theorem Vertex.normalize (v : Vertex) : v.ratio = 1 := by
  have h := v.count
  have e : ∑ a, (v.fraction a + v.opposite a) =
      ((univ.filter fun a => v.fraction a ≠ 0).card : ℝ) := by
    rw [← sum_boole]
    apply sum_congr rfl
    intro a _
    rw [v.complement, ite_not]
  rw [sum_add_distrib, ← v.permuted] at e
  have eh : ((univ.filter fun a => v.fraction a ≠ 0).card : ℝ) + v.integral =
      v.length := by exact_mod_cast h
  unfold ratio
  rw [show (v.length : ℝ)/2 - ∑ i, v.fraction i - (v.integral : ℝ)/2 = 0 by linarith,
    v.neutral]

theorem fiber_card (a : D) (ha : a ≠ 0) (i : Fin 3) : (fiber a i).card = 3 := by
  revert i ha a
  decide +kernel

theorem vertex_project (v : D → Vertex) (z : ℂ) (hz : 1 + z + z^2 = 0) (a : D) :
    vertexMean v z a = if a = 0 then 1 else 0 := by
  have hc : Fintype.card D = 9 := by decide
  unfold vertexMean
  simp_rw [Vertex.normalize, one_mul]
  by_cases h : a = 0
  · simp [h, dot, hc]
  have hl (i : Fin 3) : (∑ d : D, if dot d a = i then z^i.val else 0) =
      3 * z^i.val := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    change ((fiber a i).card : ℂ) * _ = _
    rw [fiber_card a h]; norm_num
  have he (d : D) : z ^ (dot d a).val =
      ∑ i : Fin 3, if dot d a = i then z^i.val else 0 := by simp
  simp_rw [he]
  rw [sum_comm, ite_eq_right h]
  simp_rw [hl]
  norm_num [Fin.sum_univ_succ]
  linear_combination 3 * hz

theorem all_vertices {k : ℕ} (v : Fin (k+1) → D → Vertex)
    (z : ℂ) (hz : 1 + z + z^2 = 0) (b : Labels k) :
    (∏ i, vertexMean (v i) z (b i)) = if b = 0 then 1 else 0 := by
  simp_rw [vertex_project _ z hz]
  by_cases h : b = 0
  · simp [h]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

end Multiplicity
