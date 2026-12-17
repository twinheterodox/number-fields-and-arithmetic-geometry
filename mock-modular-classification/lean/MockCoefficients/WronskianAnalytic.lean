module

public import MockCoefficients.WronskianPanel
public import MockCoefficients.WronskianExpansion

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Arcs Jet Monodromy Minors UpperHalfPlane CongruenceSubgroup
open scoped Matrix MatrixGroups Modular ModularForm

variable {F : ℍ → ℂ} {H : ℂ → ℂ} {r m L : ℕ}

def Lifts (F : ℍ → ℂ) := ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f upper ∧ restrictH f = F

theorem Lifts.slash (h : Lifts F) (g : Change) (k : ℕ) : Lifts (F ∣[(k:ℤ)] g) := by
  obtain ⟨f,hf,rfl⟩ := h
  refine ⟨fun z => actionFactor g k z * f (mob g z),fun z hz => ?_,?_⟩
  · let u : ℍ := ⟨z,hz⟩
    have hu : mob g u ∈ upper := by rw [mob_eq]; exact (g • u : ℍ).im_pos
    exact (analytic_action g k u).mul ((hf _ hu).comp (analytic_mob g u))
  · funext z
    rw [ModularForm.SL_slash_apply,zpow_neg,zpow_natCast]
    simp only [restrictH,actionFactor,den_eq,mob_eq,mul_comm]

theorem holo_analytic (h : ∀ z ∈ upper, DifferentiableAt ℂ H z) :
    AnalyticOnNhd ℂ H upper := by
  have hd : DifferentiableOn ℂ H upper := fun z hz => (h z hz).differentiableWithinAt
  exact fun _ hz => hd.analyticAt (upper_open.mem_nhds hz)

theorem panel_lifts (h : AnalyticOnNhd ℂ H upper) (a b j s n L : ℕ) :
    Lifts (panel H a b j s n L) := by
  refine ⟨fun z => numFun z ^ n * denFun z ^ (L-n) *
    (thetaSquare z ^ a * (slopeUnit * deriv thetaSquare z * denFun z ^ 2) ^ b *
      (slopeUnit * deriv numFun z * denFun z - numFun z * (slopeUnit * deriv denFun z))^(s-b)) *
        H z ^ j,fun z hz => ?_,rfl⟩
  have hb := holo_analytic theta_square_holo z hz
  have hn := holo_analytic num_diff z hz
  have hd := holo_analytic den_diff z hz
  exact (((hn.pow _).mul (hd.pow _)).mul (((hb.pow _).mul
    (((analyticAt_const.mul hb.deriv).mul (hd.pow _)).pow _)).mul
      ((((analyticAt_const.mul hn.deriv).mul hd).sub
        (hn.mul (analyticAt_const.mul hd.deriv))).pow _))).mul ((h z hz).pow _)

theorem contract_lifts {I K : Type} [Fintype I] [Field K] {B : I → ℍ → ℂ}
    (h : ∀ i, Lifts (B i)) (σ : K →+* ℂ) (c : I → K) :
    Lifts (contractRows σ c B) := by
  unfold Lifts at h
  choose f hf he using h
  refine ⟨fun z => ∑ i, σ (c i) * f i z,fun z hz => ?_,?_⟩
  · exact univ.analyticAt_fun_sum fun i _ => analyticAt_const.mul (hf i z hz)
  · funext z
    simp only [contractRows,← he,restrictH]

end Wronskian
end MockCoefficients
