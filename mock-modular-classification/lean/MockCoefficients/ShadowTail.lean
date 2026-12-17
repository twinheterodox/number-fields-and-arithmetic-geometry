module

public import MockCoefficients.AntiModes

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function

namespace Jet
open Complex Projection Filter Arcs
open UpperHalfPlane hiding I
open scoped ComplexConjugate Topology ContDiff Classical Matrix MatrixGroups Modular ModularForm

/-- A decaying periodic correction of antiholomorphic degree at most r
in the coordinate difference z - conj z. -/
structure Tail (w : ℝ) (r : ℕ) (U : ℂ → ℂ) : Prop where
  smooth : ∀ z ∈ upper, ContDiffAt ℝ ∞ U z
  period : ∀ z ∈ upper, U (z+w) = U z
  zero : Tendsto (restrictH U) atImInfty (𝓝 0)
  kill : ∀ z ∈ upper, ∀ j > r, dz^[j] U z = 0

variable {w : ℝ} {G U V : ℂ → ℂ} {a : ℕ → ℂ} {z : ℂ} {r s : ℕ}

theorem QSeries.tail (h : QSeries w G a) (ha : a 0 = 0) (r : ℕ) :
    Tail w r (factor G r) := by
  refine ⟨fun _ hz => h.smooth_factor hz _,?_,h.factor_zero ha _,?_⟩
  · intro u hu
    rw [factor,factor,h.period hu,delta,delta,map_add,conj_ofReal,add_sub_add_right_eq_sub]
  · intro u hu j hj
    rw [h.factor_iter hu,Nat.descFactorial_eq_zero_iff_lt.mpr hj,Nat.cast_zero,zero_mul]

theorem iter_scale (h : ContDiffAt ℝ ∞ U z) (c : ℂ) (j : ℕ) :
    dz^[j] (fun u => c * U u) z = c * dz^[j] U z := by
  induction j generalizing U with
  | zero => rfl
  | succ j ih =>
    have he : dz (fun u => c * U u) =ᶠ[𝓝 z] fun u => c * dz U u :=
      (nearby h).mono fun _ hu => diff_const_mul hu _ _
    rw [iterate_succ_apply,iterate_succ_apply dz j U,(iter_congr he j).eq_of_nhds]
    exact ih (smooth_diff h _)

theorem Tail.smul (h : Tail w r U) (c : ℂ) : Tail w r (fun u => c * U u) := by
  refine ⟨fun _ hu => contDiffAt_const.mul (h.smooth _ hu),
    fun _ hu => congrArg (c * ·) (h.period _ hu),?_,?_⟩
  · simpa only [mul_zero] using! h.zero.const_mul c
  · intro u hu j hj
    rw [iter_scale (h.smooth _ hu),h.kill _ hu _ hj,mul_zero]

theorem Tail.add (h : Tail w r U) (k : Tail w s V) (hle : s ≤ r) :
    Tail w r (U+V) := by
  refine ⟨fun _ hu => (h.smooth _ hu).add (k.smooth _ hu),?_,?_,?_⟩
  · intro u hu
    rw [Pi.add_apply,Pi.add_apply,h.period _ hu,k.period _ hu]
  · simpa only [zero_add] using! h.zero.add k.zero
  · intro u hu j hj
    rw [iter_add (h.smooth _ hu) (k.smooth _ hu),h.kill _ hu _ hj,
      k.kill _ hu _ (hle.trans_lt hj),zero_add]

/-- Repeated integration by parts in the conjugate variable. Each
primitive is the convergent Fourier series with zero constant chosen. -/
def antiIntegral (w : ℝ) : ℕ → (ℕ → ℂ) → ℂ → ℂ
  | 0, a => factor (primitive w a) 0
  | r+1, a => factor (primitive w a) (r+1) +
      (fun u => ((r+1:ℕ):ℂ) * antiIntegral w r (integralCoeff w a) u)

theorem QSeries.integral_tail (h : QSeries w G a) (r : ℕ) :
    Tail w r (antiIntegral w r a) := by
  induction r generalizing a G with
  | zero => exact h.primitive.tail (integral_zero w a) 0
  | succ r ih =>
    exact (h.primitive.tail (integral_zero w a) (r+1)).add
      ((ih h.primitive).smul _) (Nat.le_succ _)

theorem QSeries.integral_db (h : QSeries w G a) (ha : a 0 = 0) (r : ℕ) (hz : z ∈ upper) :
    db (antiIntegral w r a) z = factor G r z := by
  induction r generalizing a G with
  | zero =>
    rw [antiIntegral,db_factor (h.primitive_deriv ha hz),Nat.cast_zero,zero_mul,sub_zero]
    rfl
  | succ r ih =>
    have ht := (h.primitive.integral_tail r).smooth z hz
    have hd := ht.differentiableAt (by simp)
    have he := ih h.primitive (integral_zero w a)
    have hf := db_factor (h.primitive_deriv ha hz) (r+1)
    unfold db at he hf ⊢
    rw [antiIntegral,diff_add (G := fun u => ((r+1:ℕ):ℂ) * antiIntegral w r (integralCoeff w a) u)
      (factor_diff (h.primitive.holo hz) _)
      (differentiableAt_const _ |>.mul hd),diff_const_mul hd,hf,he,Nat.add_sub_cancel,
      sub_add_cancel]
    rfl

def correction (w : ℝ) (r : ℕ) (a : ℕ → ℂ) (u : ℂ) :=
  amp r * antiIntegral w r a u

theorem QSeries.correction_tail (h : QSeries w G a) (r : ℕ) :
    Tail w r (correction w r a) :=
  (h.integral_tail r).smul _

theorem QSeries.correction_db (h : QSeries w G a) (ha : a 0 = 0) (r : ℕ) (hz : z ∈ upper) :
    db (correction w r a) z = amp r * factor G r z := by
  exact (diff_const_mul (((h.integral_tail r).smooth _ hz).differentiableAt (by simp))
    I (amp r)).trans (congrArg (amp r * ·) (h.integral_db ha r hz))

end Jet

end MockCoefficients
