module

public import MockCoefficients.WronskianStable
public import Mathlib.Analysis.Asymptotics.Ring

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Arcs Jet UpperHalfPlane Asymptotics Filter Real
variable {s : Filter ℍ} {x y : ℝ} {f g : ℍ → ℂ}

def rate (x : ℝ) (z : ℍ) := Real.exp (-2 * Real.pi * x * z.im)

def Decay (s : Filter ℍ) (x : ℝ) (f : ℍ → ℂ) := f =O[s] rate x

theorem Decay.weaken (h : Decay s x f) (hxy : y ≤ x) : Decay s y f := by
  apply IsBigO.trans h
  refine IsBigO.of_bound' (.of_forall fun z => ?_)
  simp only [rate,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
  apply mul_le_mul_of_nonneg_right _ z.im_pos.le
  exact mul_le_mul_of_nonpos_left hxy (by have := Real.pi_pos; linarith)

theorem Decay.mul (h : Decay s x f) (h' : Decay s y g) :
    Decay s (x+y) (fun z => f z * g z) := by
  have he : rate (x+y) = fun z => rate x z * rate y z := by
    funext z
    unfold rate
    rw [← Real.exp_add]
    congr 1
    ring
  rw [Decay,he]
  exact IsBigO.mul h h'

theorem Decay.power (h : Decay s x f) (n : ℕ) : Decay s (n*x) (f^n) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,pow_zero]
    apply IsBigO.of_bound'
    exact .of_forall fun z => by simp [rate]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ]
    exact ih.mul h

theorem Decay.add (h : Decay s x f) (h' : Decay s x g) :
    Decay s x (fun z => f z + g z) := IsBigO.add h h'

theorem decay_sum {I : Type} (u : Finset I) (a : I → ℍ → ℂ) (h : ∀ i, Decay s x (a i)) :
    Decay s x (fun z => ∑ i ∈ u, a i z) := by
  induction u using Finset.induction with
  | empty =>
    apply IsBigO.of_bound 0
    exact .of_forall fun z => by simp
  | @insert i u hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

theorem decay_product {I : Type} (u : Finset I) (d : I → ℝ) (a : I → ℍ → ℂ)
    (h : ∀ i, Decay s (d i) (a i)) :
    Decay s (∑ i ∈ u, d i) (fun z => ∏ i ∈ u, a i z) := by
  induction u using Finset.induction with
  | empty =>
    apply IsBigO.of_bound'
    exact .of_forall fun z => by simp [rate]
  | @insert i u hi ih =>
    simp only [sum_insert hi,prod_insert hi]
    exact (h i).mul ih

end Wronskian
end MockCoefficients
