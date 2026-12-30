module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Endoscopy
open Finset

abbrev Cell := Fin 3
abbrev Square := Cell → Cell → ℕ

def row (m : Square) (i : Cell) : ℤ := ∑ j, (m i j : ℤ)
def col (m : Square) (j : Cell) : ℤ := ∑ i, (m i j : ℤ)

def oneApart (r : Cell → ℤ) : Prop :=
  ∃ n d : ℤ, (d = 1 ∨ d = -1) ∧
    ((r 0 = n + d ∧ r 1 = n ∧ r 2 = n) ∨
     (r 0 = n ∧ r 1 = n + d ∧ r 2 = n) ∨
     (r 0 = n ∧ r 1 = n ∧ r 2 = n + d))

def invPair (z : ℂ) (i a : Cell) : ℂ :=
  if a = 0 then 1 else if a = 1 then (z^2)^i.val else z^i.val

/-- Projective adelic points, rational points and level. The determinant
takes values in idele classes modulo local cubes, before division by
rational multipliers. The valuation comparison uses all finite places. -/
structure Determinant where
  P : Type
  C : Type
  [gp : Group P]
  [gc : CommGroup C]
  det : P →* C
  rational : P → Prop
  level : P → Prop
  rationalCube : ∀ a b, rational a → level b → det a * det b = 1 → det a = 1
  pos : C → Cell
  mul : ∀ a b, pos (a*b) = pos a + pos b
  left : ∀ a, rational a → pos (det a) = 0
  right : ∀ a, level a → pos (det a) = 0
  /-- Clear valuations by a rational, all units away from 37 by
  local cubes and level, and take the discrete logarithm at 37. -/
  unit37 : C
  generator : pos unit37 = 1
  clear : ∀ p, ∃ a b, rational a ∧ level b ∧
    det a * det p * det b = unit37 ^ (pos (det p)).val
  diagonal : P
  lift : det diagonal = unit37

attribute [instance] Determinant.gp Determinant.gc
namespace Determinant
variable (d : Determinant)

def Identifies : Prop :=
  (∀ x a b, d.rational a → d.level b →
      d.pos (d.det (a*x*b)) = d.pos (d.det x)) ∧
  (∀ x, d.pos (d.det x) = 0 → ∃ a b, d.rational a ∧ d.level b ∧ d.det (a*x*b) = 1) ∧
  (∀ x a b, d.det x = 1 → d.rational a → d.level b → d.det (a*x*b) = 1 →
      d.det a = 1 ∧ d.det b = 1) ∧
  (∀ x, d.pos (d.det (x*d.diagonal)) = d.pos (d.det x) + 1)

end Determinant

def energy (r : Cell → ℤ) : ℤ :=
  (r 0 - r 1)^2 + (r 1 - r 2)^2 + (r 2 - r 0)^2

def weight (z : ℂ) (r : Cell → ℤ) : ℂ := ∑ i, z^i.val * r i

theorem squareNorm (z : ℂ) (hz : 1 + z + z^2 = 0) (r : Cell → ℤ) :
    (energy r : ℂ) = 2 * weight z r * weight (z^2) r := by
  simp only [energy, weight, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Int.cast_add,
    Int.cast_pow, Int.cast_sub, show (2 : Cell).val = 2 from rfl]
  have z3 : z^3 = 1 := by linear_combination (z - 1) * hz
  have z4 : (z^2)^2 = z := by linear_combination z * z3
  rw [z4]
  linear_combination
    (-2 * ((r 0 : ℂ) * r 1 + r 0 * (r 2 : ℂ) + r 1 * (r 2 : ℂ))) * hz +
    (-2 * ((r 1 : ℂ)^2 + (r 2 : ℂ)^2)) * z3 + (-2 * (r 1 : ℂ) * r 2) * z4

private theorem small (a b c : ℤ) (h : a^2 + b^2 + c^2 = 2) :
    a^2 = 0 ∧ a = 0 ∨ a^2 = 1 ∧ (a = 1 ∨ a = -1) := by
  have lo : -1 ≤ a := by
    by_contra! h'
    have : a ≤ -2 := by omega
    nlinarith [sq_nonneg b, sq_nonneg c]
  have hi : a ≤ 1 := by
    by_contra! h'
    have : 2 ≤ a := by omega
    nlinarith [sq_nonneg b, sq_nonneg c]
  have : a = 0 ∨ a = 1 ∨ a = -1 := by omega
  rcases this with h'|h'|h' <;> subst a <;> norm_num

theorem rows (r : Cell → ℤ) (h : energy r = 2) : oneApart r ∧ (∑ i, r i) % 3 ≠ 0 := by
  unfold energy at h
  have a := small _ _ _ h
  have b := small (r 1 - r 2) (r 2 - r 0) (r 0 - r 1) (by linear_combination h)
  have c := small (r 2 - r 0) (r 0 - r 1) (r 1 - r 2) (by linear_combination h)
  rw [Fin.sum_univ_three]
  refine ⟨?_, by omega⟩
  by_cases h01 : r 0 = r 1
  · exact ⟨r 0, r 2 - r 0, by omega, Or.inr (Or.inr (by omega))⟩
  by_cases h02 : r 0 = r 2
  · exact ⟨r 0, r 1 - r 0, by omega, Or.inr (Or.inl (by omega))⟩
  exact ⟨r 1, r 0 - r 1, by omega, Or.inl (by omega)⟩

theorem force (m : Square) (z : ℂ) (hz : 1 + z + z^2 = 0)
    (h : weight z (row m) * weight (z^2) (row m) = 1) :
    oneApart (row m) ∧ (∑ i, row m i) % 3 ≠ 0 ∧ weight z (col m) ≠ 0 := by
  have e := squareNorm z hz (row m)
  rw [mul_assoc, h, mul_one] at e
  obtain ⟨a,b⟩ := rows (row m) (by exact_mod_cast e)
  refine ⟨a,b,fun zero => ?_⟩
  have ec := squareNorm z hz (col m)
  rw [zero, mul_zero, zero_mul] at ec
  have hc : energy (col m) = 0 := by exact_mod_cast ec
  unfold energy at hc
  have eq1 : col m 0 = col m 1 := by nlinarith [sq_nonneg (col m 1 - col m 2), sq_nonneg (col m 2 - col m 0)]
  have eq2 : col m 1 = col m 2 := by nlinarith [sq_nonneg (col m 2 - col m 0), sq_nonneg (col m 0 - col m 1)]
  apply b
  rw [show ∑ i, row m i = ∑ j, col m j from sum_comm, Fin.sum_univ_three]
  omega

end Endoscopy
