module

public import Endoscopy.Square
public import Mathlib.Data.Finset.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section
noncomputable section
namespace Endoscopy
open Finset

/-- Simple-root coordinates in the product of the two open chambers. -/
abbrev Lattice := Fin 16 → ℤ
abbrev Test := Lattice → ℂ

structure Frequency where
  val : Test
  unit : val 0 = 1
  shift : ∀ x y, val (x + y) = val x * val y

def Trivial (u : Frequency) : Prop := ∀ x, u.val x = 1

open Classical in
def coeff (u : Frequency) (a : ℂ) : ℂ := if Trivial u then a else 0

def Has (f : Test) (c : ℂ) : Prop :=
  ∃ (I : Type) (s : Finset I) (u : I → Frequency) (a : I → ℂ),
    (∀ x ≥ (1 : Lattice), f x = ∑ i ∈ s, a i * (u i).val x) ∧
    c = ∑ i ∈ s, coeff (u i) (a i)

variable {I : Type}

private theorem eliminate (s : Finset I) (u : I → Frequency) (a : I → ℂ) (b : Lattice)
    (h : ∀ x ≥ b, ∑ i ∈ s, a i * (u i).val x = 0) :
    ∑ i ∈ s, coeff (u i) (a i) = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing a b with
  | _ s ih =>
    by_cases ht : ∀ i ∈ s, Trivial (u i)
    · rw [← h b le_rfl]
      exact sum_congr rfl fun i hi => by rw [coeff, ite_eq_left (ht i hi), ht i hi b, mul_one]
    push Not at ht
    obtain ⟨j,hj,hj'⟩ := ht
    unfold Trivial at hj'
    push Not at hj'
    obtain ⟨d,hd⟩ := hj'
    let w := (u j).val d
    let a' := fun i => a i * ((u i).val d - w)
    have step : ∀ x ≥ b ⊔ (b - d), ∑ i ∈ s.erase j, a' i * (u i).val x = 0 := by
      intro x hx
      have hx' : b ≤ x + d := fun i => sub_le_iff_le_add.mp ((sup_le_iff.mp hx).2 i)
      rw [sum_erase s (f := fun i => a' i * (u i).val x) (a := j) (by simp [a',w])]
      calc
        _ = (∑ i ∈ s, a i * (u i).val (x + d)) - (∑ i ∈ s, a i * (u i).val x) * w := by
          rw [sum_mul, ← sum_sub_distrib]
          exact sum_congr rfl fun i _ => by rw [(u i).shift]; dsimp [a']; ring
        _ = 0 := by rw [h _ hx', h _ (sup_le_iff.mp hx).1, zero_mul, sub_zero]
    have hs := ih _ (erase_ssubset hj) a' _ step
    have swap : (∑ i ∈ s, coeff (u i) (a i)) * (1 - w) = 0 := by
      rw [sum_mul, ← hs, sum_erase s (f := fun i => coeff (u i) (a' i)) (a := j) (by simp [a',w,coeff])]
      apply sum_congr rfl
      intro i _
      by_cases he : Trivial (u i)
      · simp [coeff,he,a',he d]
      · simp [coeff,he]
    exact (mul_eq_zero.mp swap).resolve_right (sub_ne_zero.mpr (Ne.symm hd))

namespace Has

theorem zero : Has (fun _ => 0) 0 :=
  ⟨Empty,∅,Empty.elim,Empty.elim,by simp,by simp⟩

theorem atom (u : Frequency) (a : ℂ) : Has (fun x => a * u.val x) (coeff u a) :=
  ⟨Unit,{()},fun _ => u,fun _ => a,by simp,by simp⟩

variable {f g : Test} {c d : ℂ}

theorem add (p : Has f c) (q : Has g d) : Has (fun x => f x + g x) (c + d) := by
  obtain ⟨I,s,u,a,h,rfl⟩ := p
  obtain ⟨J,t,v,b,k,rfl⟩ := q
  refine ⟨I ⊕ J,s.disjSum t,Sum.elim u v,Sum.elim a b,fun x hx => ?_,?_⟩
  · simp [sum_disjSum,h x hx,k x hx]
  · simp [sum_disjSum]

theorem scale (w : ℂ) (p : Has f c) : Has (fun x => w * f x) (w * c) := by
  classical
  obtain ⟨I,s,u,a,h,rfl⟩ := p
  refine ⟨I,s,u,fun i => w * a i,fun x hx => ?_,?_⟩
  · simp [h x hx,mul_sum,mul_assoc]
  · rw [mul_sum]
    apply sum_congr rfl
    intro i _
    unfold coeff
    split <;> simp

theorem total (s : Finset I) (v : I → Test) (a : I → ℂ)
    (h : ∀ i ∈ s, Has (v i) (a i)) : Has (fun x => ∑ i ∈ s, v i x) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem unique (p : Has f c) (q : Has g d) (h : ∀ x ≥ (1 : Lattice), f x = g x) : c = d := by
  obtain ⟨I,s,u,a,k,l⟩ := p.add (q.scale (-1))
  have hx := eliminate s u a 1 fun x hx => by rw [← k _ hx]; dsimp only; rw [h x hx]; ring
  rw [hx] at l
  linear_combination l

end Has
end Endoscopy
