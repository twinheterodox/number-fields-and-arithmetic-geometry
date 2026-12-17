module

public import MockCoefficients.TaylorCycle
public import MockCoefficients.Characters
public import Mathlib.Algebra.MonoidAlgebra.Lift

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Minors PowerSeries
variable {R : Type} [CommRing R] {q : ℕ} [NeZero q]

def wave (q : ℕ) [NeZero q] (j : ℕ) : Multiplicative (ZMod q) →* ℂ where
  toFun a := Projection.phase q a.toAdd.val j
  map_one' := by simp [Projection.phase]
  map_mul' a b := by
    change Projection.phase q (a.toAdd + b.toAdd).val j = _
    simp only [Projection.phase,ZMod.val_add,← pow_add,← Nat.add_mul]
    exact (Projection.equality (NeZero.pos q) _ _).mpr ((Nat.mod_modEq _ _).mul_right j)

def evaluate (ρ : R →+* ℂ) (q : ℕ) [NeZero q] (j : ℕ) : Cyclic R q →+* ℂ :=
  AddMonoidAlgebra.liftNCRingHom ρ (wave q j) (fun _ _ => Commute.all _ _)

theorem eval_single (ρ : R →+* ℂ) (j : ℕ) (a : ZMod q) (c : R) :
    evaluate ρ q j (.single a c) = Projection.phase q a.val j * ρ c := by
  rw [evaluate,AddMonoidAlgebra.liftNCRingHom_single,mul_comm]
  rfl

theorem eval_shift (ρ : R →+* ℂ) (q : ℕ) [NeZero q] (j : ℕ) :
    evaluate ρ q j (shift R q).val = Projection.root q ^ j := by
  change evaluate ρ q j (.single 1 1) = _
  rw [eval_single,map_one,mul_one,Projection.phase,ZMod.val_one_eq_one_mod]
  apply (Projection.equality (NeZero.pos q) _ _).mpr
  simpa using (Nat.mod_modEq 1 q).mul_right j

theorem eval_neutral (ρ : R →+* ℂ) (q : ℕ) [NeZero q] (j : ℕ) (c : R) :
    evaluate ρ q j (neutral R q c) = ρ c := by
  change evaluate ρ q j (.single 0 c) = _
  simp [eval_single,Projection.phase]

theorem trace (ρ : R →+* ℂ) (x : Cyclic R q) :
    ρ (x.coeff 0) = (q:ℂ)⁻¹ * ∑ j ∈ range q, evaluate ρ q j x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,map_add,sum_add_distrib,mul_add,hx,hy]
  | single a c =>
    have he : a.val ≡ 0 [MOD q] ↔ a = 0 := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt a),Nat.zero_mod,ZMod.val_eq_zero]
    have ht := Projection.coefficient (NeZero.pos q) a.val 0 (ρ c)
    simp only [Projection.average,he,show ∀ j, Projection.phase q 0 j = 1 by
      intro j; simp [Projection.phase],inv_one,one_mul] at ht
    simp only [AddMonoidAlgebra.coeff_single,Finsupp.single_apply,eval_single,ht]
    split_ifs <;> simp_all

theorem trace_series (ρ : R →+* ℂ) (f : PowerSeries (Cyclic R q)) :
    PowerSeries.map ρ (project q f) =
      C ((q:ℂ)⁻¹) * ∑ j ∈ range q, PowerSeries.map (evaluate ρ q j) f := by
  ext n
  simp only [coeff_map,project_coeff,trace,coeff_C_mul,map_sum]

end FrameSpan
end MockCoefficients
