module

public import MockCoefficients.TaylorMonomial

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function
open scoped Classical

open PowerSeries
variable {R : Type} [CommRing R] {v : (PowerSeries R)ˣ}

theorem local_below (v : (PowerSeries R)ˣ) (h : ℕ) {m n : ℕ} (hm : n < m) (c : R) :
    coeff n (localTerm v h m c) = 0 := by
  rw [localTerm,mul_assoc,coeff_C_mul,coeff_X_pow_mul',ite_eq_right hm.not_ge,mul_zero]

theorem local_diag (hv : constantCoeff v.val = 1) (h m : ℕ) (c : R) :
    coeff m (localTerm v h m c) = c := by
  rw [localTerm,mul_assoc,coeff_C_mul,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,
    coeff_zero_eq_constantCoeff_apply]
  have he : Units.map constantCoeff.toMonoidHom v = 1 := Units.ext hv
  have hp := congrArg Units.val (map_zpow (Units.map constantCoeff.toMonoidHom) v ((m:ℤ)-h))
  rw [he,one_zpow] at hp
  change constantCoeff (v ^ ((m:ℤ)-h)).val = 1 at hp
  rw [hp,mul_one]

def reexpand (v : (PowerSeries R)ˣ) (h N : ℕ) (c : ℕ → R) :=
  ∑ m ∈ range N, localTerm v h m (c m)

theorem finite_reexpansion (hv : constantCoeff v.val = 1) (f : PowerSeries R) (h N : ℕ) :
    ∃ c, ∀ n < N, coeff n (reexpand v h N c) = coeff n f := by
  induction N with
  | zero => exact ⟨fun _ => 0,by simp⟩
  | succ N ih =>
    obtain ⟨c,hc⟩ := ih
    let a := coeff N f - coeff N (reexpand v h N c)
    let b := Function.update c N a
    have he : reexpand v h (N+1) b = reexpand v h N c + localTerm v h N a := by
      unfold reexpand
      rw [sum_range_succ,show b N = a from Function.update_self ..]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      rw [show b i = c i from Function.update_of_ne (mem_range.mp hi).ne _ _]
    refine ⟨b,fun n hn => ?_⟩
    rw [he,map_add]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hl|rfl
    · rw [local_below v h hl,add_zero,hc n hl]
    · rw [local_diag hv]
      unfold a
      ring

end Minors
end MockCoefficients
