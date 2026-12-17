module

public import MockCoefficients.JetShadow

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


namespace Jet
open Complex Projection Filter
open scoped ComplexConjugate Topology ContDiff Classical

def upper := {z : ℂ | 0 < z.im}

theorem upper_open : IsOpen upper :=
  isOpen_lt continuous_const continuous_im

structure WithShadow (r : ℕ) (F G : ℂ → ℂ) : Prop where
  smooth : ∀ z ∈ upper, ContDiffAt ℝ ∞ F z
  holo : ∀ z ∈ upper, DifferentiableAt ℂ G z
  shadow : ∀ z ∈ upper, xi r F z = G z

variable {F G : ℂ → ℂ} {z : ℂ} {r : ℕ}

theorem WithShadow.iter_db (h : WithShadow r F G) (j : ℕ) (hz : z ∈ upper) :
    dz^[j] (db F) z = (amp r * r.descFactorial j) * factor G (r-j) z := by
  induction j generalizing z with
  | zero =>
    simpa only [iterate_zero_apply,Nat.sub_zero,Nat.descFactorial_zero,
      Nat.cast_one,mul_one,factor] using db_shadow hz (h.shadow z hz)
  | succ j ih =>
    have he : dz^[j] (db F) =ᶠ[𝓝 z] (fun u =>
        (amp r * r.descFactorial j) * factor G (r-j) u) :=
      (upper_open.eventually_mem hz).mono fun _ hu => ih hu
    have hh := h.holo z hz
    have hd := dz_factor hh (r-j)
    unfold dz at hd
    rw [iterate_succ_apply']
    refine (diff_congr he (-I)).trans ?_
    rw [diff_const_mul (factor_diff hh _) _ _,hd,
      Nat.descFactorial_succ,Nat.cast_mul,Nat.sub_sub]
    ring

theorem WithShadow.db_iter (h : WithShadow r F G) (j : ℕ) (hz : z ∈ upper) :
    db (dz^[j] F) z = (amp r * r.descFactorial j) * factor G (r-j) z :=
  (iter_commute ((upper_open.eventually_mem hz).mono h.smooth) j).trans (h.iter_db j hz)

theorem holo_of_db_zero (h : DifferentiableAt ℝ F z) (hb : db F z = 0) :
    DifferentiableAt ℂ F z := by
  rw [differentiableAt_iff_restrictScalars ℝ h]
  refine ⟨dz F z • ContinuousLinearMap.id ℂ ℂ,?_⟩
  ext v
  rw [split F z v,hb,zero_mul,add_zero]
  rfl

/-- The holomorphic derivative of order r+1 needs no hypothesis on the
constant coefficient or algebraicity of the polar part. -/
theorem WithShadow.holomorphic (h : WithShadow r F G) (hz : z ∈ upper) :
    DifferentiableAt ℂ (dz^[r+1] F) z := by
  apply holo_of_db_zero ((iter_smooth (h.smooth z hz) _).differentiableAt (by simp))
  rw [h.db_iter _ hz,Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_self _)]
  simp

end Jet

end MockCoefficients
