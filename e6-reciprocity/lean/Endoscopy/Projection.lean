module

public import Endoscopy.Extraction
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace Endoscopy
open Finset

structure Cube where
  z : ℂ
  sum : 1 + z + z^2 = 0
  bar : star z = z^2

namespace Cube
variable (u : Cube)

theorem cube : u.z^3 = 1 := by linear_combination (u.z - 1) * u.sum

theorem plain (a : Cell) : ∑ i, invPair u.z i a = if a = 0 then 3 else 0 := by
  have aux : (u.z^2)^2 = u.z := by linear_combination u.z * u.cube
  fin_cases a <;> simp [Fin.sum_univ_three,invPair,aux] <;> linear_combination u.sum

theorem twist (a : Cell) :
    ∑ i : Cell, u.z^i.val * invPair u.z i a = if a = 1 then 3 else 0 := by
  have aux : (u.z^2)^2 = u.z := by linear_combination u.z * u.cube
  fin_cases a <;> simp [Fin.sum_univ_three,invPair,aux]
  · exact u.sum
  · linear_combination 2 * u.cube
  · linear_combination u.sum + aux

end Cube

def marked (u : Cube) (F : Cell → Cell → ℂ) (i j : Cell) : ℂ :=
  ∑ a, ∑ b, invPair u.z i a * invPair u.z j b * F a b

theorem first (u : Cube) (F : Cell → Cell → ℂ) :
    (∑ i : Cell, u.z^i.val * ∑ j, marked u F i j) = 9 * F 1 0 := by
  have aux (i : Cell) : ∑ j, marked u F i j = ∑ a, invPair u.z i a * (3 * F a 0) := by
    unfold marked
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    simp_rw [mul_assoc, ← mul_sum, ← sum_mul, u.plain]
    simp
  simp_rw [aux,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, u.twist]
  simp
  norm_num

theorem flip (u : Cube) (F : Cell → Cell → ℂ) (i j : Cell) :
    marked u F i j = marked u (fun a b => F b a) j i := by
  unfold marked
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by rw [mul_comm (invPair _ _ a)]

theorem second (u : Cube) (P : Cell → ℂ) :
    ∑ j, ∑ k, invPair u.z j k * P k = 3 * P 0 := by
  rw [sum_comm]
  simp_rw [← sum_mul,u.plain]
  simp

/-- The spectral identity for the separate markings. The columns of the
stable expansion label transported elements, before either projection. -/
structure Stabilization (u : Cube) (g : Cell → Cell → Test) (x : Cell → Test) where
  stable : Cell → Cell → Test
  minor : Cell → Test
  phase : ℂ
  norm : phase * star phase = 1
  ambient : ∀ t ≥ (1 : Lattice), ∀ i j, g i j t = marked u (fun a b => stable a b t) i j
  scalar : ∀ t ≥ (1 : Lattice), 3 * stable 1 0 t = phase * minor 0 t
  proper : ∀ t ≥ (1 : Lattice), ∀ j, x j t = ∑ k, invPair u.z j k * minor k t

/-- After both projections, the nine-term sum equals a phase times
the sum over three adjoint translates. No denominators remain. -/
theorem project {u : Cube} {g : Cell → Cell → Test} {x : Cell → Test}
    (p : Stabilization u g x) (t : Lattice) (ht : 1 ≤ t) :
    (∑ i : Cell, u.z^i.val * ∑ j, g i j t) = p.phase * ∑ j, x j t := by
  simp_rw [p.ambient t ht,p.proper t ht]
  rw [first,second]
  linear_combination 3 * p.scalar t ht

def factor : ℂ := 432 * 51840

theorem compare {u : Cube} {g : Cell → Cell → Test} {x : Cell → Test}
    (p : Stabilization u g x) {m : Square} (hg : ∀ i j, Has (g i j) (factor * m i j))
    (a : Cell → ℂ) (hx : ∀ j, Has (x j) (a j)) :
    factor * weight u.z (row m) = p.phase * ∑ j, a j := by
  have he := Has.unique
    (Has.total univ (fun i t => u.z^i.val * ∑ j, g i j t)
      (fun i => u.z^i.val * ∑ j, factor * m i j)
      (fun i _ => (Has.total univ _ _ (fun j _ => hg i j)).scale _))
    ((Has.total univ x a (fun j _ => hx j)).scale p.phase) (project p)
  rw [← he,weight,mul_sum]
  apply sum_congr rfl
  intro i _
  unfold row
  simp only [Int.cast_sum,Int.cast_natCast,← mul_sum]
  ring

theorem unitWeight {u : Cube} {m : Square} {w : ℂ} (hw : w * star w = 1)
    (e : factor * weight u.z (row m) = w * factor) :
    weight u.z (row m) * weight (u.z^2) (row m) = 1 := by
  have hs : star (weight u.z (row m)) = weight (u.z^2) (row m) := by
    have h : starRingEnd ℂ u.z = u.z^2 := u.bar
    simp [weight,h]
  rw [← hs]
  rw [mul_comm w] at e
  have he := mul_left_cancel₀ (by norm_num [factor] : factor ≠ 0) e
  rw [he,hw]

end Endoscopy
