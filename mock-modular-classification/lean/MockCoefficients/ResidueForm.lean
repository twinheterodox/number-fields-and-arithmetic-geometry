module

public import MockCoefficients.Harmonic
public import MockCoefficients.ProjectedLevel
public import MockCoefficients.PolarProjection

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Jet
open Complex Projection Filter Function
open scoped ComplexConjugate Topology ContDiff Classical


open UpperHalfPlane hiding I
open Arcs Coordinates Finset
open scoped Modular ModularForm

variable {M r q w d : ℕ} {F G : ℂ → ℂ} {z : ℂ}

def projectedShadow (s : ℝ) (q a : ℕ) (G : ℂ → ℂ) (z : ℂ) :=
  reverseAverage q a (fun j => G (z + shift s q j))

theorem shift_upper (hz : z ∈ upper) (s : ℝ) : z + s ∈ upper := by
  change 0 < (z + s).im
  simpa using (show 0 < z.im from hz)

theorem WithShadow.projected (h : WithShadow r F G) (s : ℝ) (q a : ℕ) :
    WithShadow r (project s q a F) (projectedShadow s q a G) := by
  constructor
  · intro u hu
    unfold project average
    refine contDiffAt_const.mul (ContDiffAt.sum fun j _ => contDiffAt_const.mul ?_)
    exact (h.smooth _ (shift_upper hu _)).comp u (contDiffAt_id.add contDiffAt_const)
  · intro u hu
    unfold projectedShadow reverseAverage
    refine (differentiableAt_const _).mul (DifferentiableAt.fun_sum fun j _ =>
      (differentiableAt_const _).mul ?_)
    exact (h.holo _ (shift_upper hu _)).comp u (differentiableAt_id.add (differentiableAt_const _))
  · intro u hu
    rw [xi_project r (fun j _ => (h.smooth _ (shift_upper hu _)).differentiableAt (by simp))]
    exact congrArg (reverseAverage q a) (funext fun j => h.shadow _ (shift_upper hu _))

theorem Maass.projected (h : Maass M r F G) (hq : 0 < q) (w a : ℕ) :
    Maass (M*q^2) r (project w q a F) (projectedShadow w q a G) := by
  have hs := h.toWithShadow.projected w q a
  have hp := Coordinates.projected h.growth le_top w q a
  refine ⟨hs,mul_pos h.level (pow_pos hq _),invariant_project hq w a h.invariant,
    hp,fun γ => ?_⟩
  rw [← cuspShadow_eq]
  apply (hs.acted γ).decay (K := ⊤)
  rw [acted_eq]
  exact hp γ

theorem projected_bol (h : WithShadow r F G) (s : ℝ) (q a : ℕ) (hz : z ∈ upper) :
    bol r (project s q a F) z = project s q a (bol r F) z := by
  have he (m : ℕ) (u : ℂ) (hu : u ∈ upper) :
      dz^[m] (project s q a F) u = project s q a (dz^[m] F) u := by
    induction m generalizing u with
    | zero => rfl
    | succ m ih =>
      have hh : dz^[m] (project s q a F) =ᶠ[𝓝 u] project s q a (dz^[m] F) :=
        (upper_open.eventually_mem hu).mono ih
      have hd (j : ℕ) (_ : j ∈ range q) : DifferentiableAt ℝ (dz^[m] F)
          (u + ↑(shift s q j)) := (iter_smooth (h.smooth _ (shift_upper hu _)) _).differentiableAt
            (by simp)
      rw [iterate_succ_apply',iterate_succ_apply' dz m F]
      refine (diff_congr hh (-I)).trans ?_
      rw [diff,project_deriv hd,project_deriv hd]
      simp only [project,average,dz,diff,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
  rw [bol,he _ _ hz]
  simp only [project,average,bol,div_eq_mul_inv,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

end Jet
end MockCoefficients
