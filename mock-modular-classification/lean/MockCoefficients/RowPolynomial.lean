module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Monodromy
open Polynomial Finset Function
open scoped Classical

abbrev Row := ℂ × ℂ

inductive Regular : (Row → ℂ) → Prop
  | scalar (a : ℂ) : Regular (fun _ => a)
  | fst : Regular Prod.fst
  | snd : Regular Prod.snd
  | add {f g} : Regular f → Regular g → Regular (fun x => f x + g x)
  | mul {f g} : Regular f → Regular g → Regular (fun x => f x * g x)

variable {f g : Row → ℂ}

theorem Regular.neg (h : Regular f) : Regular (fun x => -f x) := by
  simpa only [neg_one_mul] using (scalar (-1)).mul h

theorem Regular.sub (h : Regular f) (k : Regular g) : Regular (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

theorem Regular.pow (h : Regular f) (n : ℕ) : Regular (fun x => f x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact scalar 1
  | succ n ih => simp only [pow_succ]; exact ih.mul h

theorem Regular.comp {u : Row → Row} (h : Regular f)
    (a : Regular fun x => (u x).1) (b : Regular fun x => (u x).2) :
    Regular (fun x => f (u x)) := by
  induction h with
  | scalar c => exact scalar c
  | fst => exact a
  | snd => exact b
  | add _ _ ih ig => exact ih.add ig
  | mul _ _ ih ig => exact ih.mul ig

theorem regular_sum {ι : Type} {s : Finset ι} {g : ι → Row → ℂ}
    (h : ∀ i ∈ s, Regular (g i)) : Regular (fun x => ∑ i ∈ s, g i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .scalar 0
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))

theorem Regular.curve (h : Regular f) (p q : ℂ[X]) :
    ∃ r : ℂ[X], ∀ t, r.eval t = f (p.eval t,q.eval t) := by
  induction h with
  | scalar c => exact ⟨C c,fun t => eval_C⟩
  | fst => exact ⟨p,fun _ => rfl⟩
  | snd => exact ⟨q,fun _ => rfl⟩
  | add _ _ ih ig =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := ig
    exact ⟨a+b,fun t => by rw [eval_add,ha,hb]⟩
  | mul _ _ ih ig =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := ig
    exact ⟨a*b,fun t => by rw [eval_mul,ha,hb]⟩

end Monodromy
end MockCoefficients
