module

public import MockCoefficients.ChartPeak
public import MockCoefficients.CuspPrimitive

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

open CongruenceSubgroup
variable {H : ℂ → ℂ}

def realTest (a : ℂ) (F : ℂ → ℂ) (u : ℍ) := Real.exp (a * F u).re

/-- In weight zero a real component is the real part of a periodic
holomorphic function, separately at each cusp. -/
theorem Solution.weight_zero_chart (hs : Solution 0 F H G) (hi : Principal M 0 F)
    (hh : CuspSeries M 0 H) (hg : CuspSeries M 0 G) (a : ℂ) (γ : Change) :
    ∃ U : ℂ → ℂ, (∀ u ∈ upper, U (u+(M:ℝ)) = U u) ∧
      (∀ u ∈ upper, DifferentiableAt ℂ U u) ∧ IsBoundedAtImInfty (restrictH U) ∧
      ∀ z : ℍ, realTest a F (γ • z) = ‖U z‖ := by
  obtain ⟨b,d,P,c,hp,hb,hd,_,he⟩ := hs.cusp_expansion hi hh hg γ
  let T := primitive M d
  let U (u : ℂ) := Complex.exp (a * (P u + c) + conj (a * amp 0) * T u)
  refine ⟨U,fun u hu => ?_,fun u hu => ?_,?_,fun z => ?_⟩
  · unfold U T
    rw [hp.period hu,hd.primitive.period hu]
  · exact ((differentiableAt_const _ |>.mul ((hp.holo hu).add_const c)).add
      (differentiableAt_const _ |>.mul (hd.primitive.holo hu))).cexp
  · have hx := tendsto_atImInfty_of_hasSum_qExpansion hp.pos hp.atH
    have hy := tendsto_atImInfty_of_hasSum_qExpansion hd.pos hd.primitive.atH
    exact (((hx.add_const c).const_mul a).add (hy.const_mul (conj (a * amp 0)))).cexp.isBigO_one ℝ
  · have hx : F (γ • z : ℍ) = P z + amp 0 * conj (T z) + c := by
      simpa [acted,pull,weight,mob_eq,correction,antiIntegral,factor,T] using he z z.im_pos
    unfold U
    rw [realTest,hx,Complex.norm_exp,
      show a * (P z + amp 0 * conj (T z) + c) =
        a * (P z + c) + conj (conj (a * amp 0) * T z) by
        rw [map_mul,starRingEnd_self_apply]; ring,add_re,add_re,conj_re]

theorem Solution.weight_zero_const (hs : Solution 0 F H G) (hi : Principal M 0 F)
    (hh : CuspSeries M 0 H) (hg : CuspSeries M 0 G) (w v : ℍ) : F w = F v := by
  have hm := (hs.maass hi hh hg).level
  let : NeZero M := ⟨hm.ne'⟩
  have test (a : ℂ) : (a * F w).re = (a * F v).re := by
    have ht (γ) (hγ : γ ∈ CongruenceSubgroup.Gamma M) (z : ℍ) :
        realTest a F (γ • z) = realTest a F z := by
      have he := congrFun (hi γ hγ) z
      have he' : F (γ • z : ℍ) = F z := by simpa [ModularForm.SL_slash_apply,restrictH] using he
      rw [realTest,realTest,he']
    exact Real.exp_injective (chart_constant (by exact_mod_cast hm : 0 < (M:ℝ)) ht
      (hs.weight_zero_chart hi hh hg a) w v)
  exact Complex.ext (by simpa using test 1) (by simpa using test I)

end Jet
end MockCoefficients
