module

public import MockCoefficients.WronskianPanelGrowth
public import MockCoefficients.OrbitCusp

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Arcs Jet UpperHalfPlane
open scoped Matrix MatrixGroups Modular ModularForm
variable {Γ : Subgroup Change} {k : ℕ} {f : ℂ → ℂ}

theorem cusp_strips {F : ℍ → ℂ} {w : ℝ} {d : ℕ} (h : Expansion w d F) :
    OnStrips (-(d/w)) F := by
  obtain ⟨C,A,hc⟩ := isBoundedAtImInfty_iff.mp h.bdd
  refine fun _ => ⟨C,A,fun z hz _ => ?_⟩
  have he := hc z hz
  rw [clear,norm_mul,norm_pow,Periodic.norm_qParam,← Real.exp_nat_mul] at he
  rw [rate,show -2*Real.pi*(-((d:ℝ)/w))*z.im =
      -((d:ℝ)*(-2*Real.pi*(z:ℂ).im/w)) by change _ = -((d:ℝ)*(-2*Real.pi*z.im/w)); ring,
    Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact he

theorem uniform_cusps [Γ.FiniteIndex] (hf : Invariant Γ k f)
    (he : ∀ g : Change, ∃ (w : ℝ) (d : ℕ), Expansion w d (restrictH f ∣[(k:ℤ)] g)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ g : Change, OnStrips (-B) (restrictH f ∣[(k:ℤ)] g) := by
  let T := Set.range (atCusp k f)
  let _ : Fintype T := hf.orbit.fintype
  have hx (t : T) : ∃ b : ℝ, OnStrips (-b) t.val := by
    obtain ⟨u,hu⟩ := t.property
    obtain ⟨w,d,hd⟩ := he u⁻¹
    rw [← hu]
    exact ⟨_,cusp_strips hd⟩
  choose b hb using hx
  obtain ⟨U,hU⟩ := (Set.finite_range b).bddAbove
  refine ⟨max 0 U,le_max_left _ _,fun g => ?_⟩
  let t : T := ⟨atCusp k f g⁻¹,Set.mem_range_self _⟩
  have ht : t.val = restrictH f ∣[(k:ℤ)] g := by simp [t,atCusp]
  rw [← ht]
  exact (hb t).weaken (neg_le_neg ((hU (Set.mem_range_self t)).trans (le_max_right _ _)))

theorem moved_cusps [Γ.FiniteIndex] (hf : Invariant Γ k f)
    (he : ∀ g : Change, ∃ (w : ℝ) (d : ℕ), Expansion w d (restrictH f ∣[(k:ℤ)] g)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ g : Change, OnStrips (-B) (fun z => f (g • z : ℍ)) := by
  obtain ⟨B,hb,hg⟩ := uniform_cusps hf he
  refine ⟨B+1,by positivity,fun g => ?_⟩
  have ht := (hg g).mul ((slow_den g).pow k (-1) (by norm_num))
  have hx : (fun z => ((restrictH f ∣[(k:ℤ)] g) z) * den g z ^ k) =
      fun z : ℍ => f (g • z : ℍ) := by
    funext z
    rw [moved_weight,actionFactor,mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ (den_ne g z)),mul_one]
    rfl
  rwa [hx,show -B + -1 = -(B+1) by ring] at ht

end Wronskian
end MockCoefficients
