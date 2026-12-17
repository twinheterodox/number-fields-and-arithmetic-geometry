module

public import MockCoefficients.CuspDerivative

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function

namespace Jet
open Complex Projection Filter Arcs
open UpperHalfPlane hiding I
open scoped ComplexConjugate Topology ContDiff Classical Matrix MatrixGroups Modular ModularForm

open Coordinates CongruenceSubgroup
variable {M r : ℕ} {F G : ℂ → ℂ}

theorem larger_bound {f : ℍ → ℂ} {w : ℝ} (hw : 0 < w) {d : ℕ}
    (h : IsBoundedAtImInfty (clear w d f)) (n : ℕ) :
    IsBoundedAtImInfty (clear w (n+d) f) := by
  have hq : IsBoundedAtImInfty (fun u : ℍ => Periodic.qParam w u ^ n) :=
    ((qParam_tendsto_atImInfty hw).pow n).isBigO_one ℝ
  rw [show clear w (n+d) f = (fun u : ℍ => Periodic.qParam w u ^ n) * clear w d f by
    funext u; simp only [clear,Pi.mul_apply,pow_add,mul_assoc]]
  exact BoundedAtFilter.mul hq h

/-- Every finite polar part modulo bounded terms can be cleared at any
positive integral width, even when presented with other denominators. -/
theorem clear_polar {K : IntermediateField ℚ ℂ} {f : ℍ → ℂ} (hM : 0 < M)
    (h : Over K f) : ∃ d, IsBoundedAtImInfty (clear M d f) := by
  have hw : 0 < (M:ℝ) := by exact_mod_cast hM
  induction h with
  | @bounded f hb =>
    refine ⟨0,?_⟩
    rw [show clear M 0 f = f by funext u; simp [clear]]
    exact hb
  | @term t _ =>
    obtain ⟨d,hd⟩ := exists_nat_gt (t*M)
    have hn : t - d/M < 0 :=
      sub_neg.mpr ((lt_div_iff₀ (by exact_mod_cast hM : 0 < (M:ℚ))).mpr hd)
    refine ⟨d,?_⟩
    rw [show clear M d (exponential t) = exponential (t - d/M) by
      funext u
      rw [clear,Periodic.qParam,exponential,exponential,← exp_nat_mul,← exp_add]
      congr 1
      push_cast
      ring]
    exact (tendsto_exponential hn).isBigO_one ℝ
  | @add f k _ _ hf hk =>
    obtain ⟨m,hm⟩ := hf
    obtain ⟨n,hn⟩ := hk
    refine ⟨m+n,?_⟩
    rw [show clear M (m+n) (f+k) = clear M (n+m) f + clear M (m+n) k by
      funext u; simp only [clear,Pi.add_apply,mul_add,Nat.add_comm n m]]
    exact BoundedAtFilter.add (larger_bound hw hm n) (larger_bound hw hn m)
  | @smul c f _ _ ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨m,?_⟩
    rw [show clear M m (c • f) = c • clear M m f by
      funext u; simp only [clear,Pi.smul_apply,smul_eq_mul,mul_left_comm]]
    exact BoundedAtFilter.smul _ hm

theorem translate_period {k : ℤ} (h : restrictH F ∣[k] (ModularGroup.T ^ (M:ℤ)) = restrictH F)
    (u : ℂ) (hu : u ∈ upper) : F (u+(M:ℝ)) = F u := by
  have he := congrFun h (⟨u,hu⟩ : ℍ)
  rw [ModularForm.SL_slash_apply,modular_T_zpow_smul,ModularGroup.denom_apply] at he
  simp only [ModularGroup.coe_T_zpow] at he
  simpa [restrictH,coe_vadd,add_comm] using he

theorem principal_period (h : ∀ g ∈ CongruenceSubgroup.Gamma M, restrictH F ∣[-(r:ℤ)] g = restrictH F)
    (s : Change) (u : ℂ) (hu : u ∈ upper) : acted s r F (u+(M:ℝ)) = acted s r F u := by
  let t := ModularGroup.T ^ (M:ℤ)
  have ht : t ∈ CongruenceSubgroup.Gamma M := by
    simpa only [Int.natAbs_natCast] using ModularGroup_T_pow_mem_Gamma M M dvd_rfl
  have hg := (Gamma_normal M).conj_mem t ht s
  apply translate_period (k := -(r:ℤ)) _ u hu
  rw [acted_eq,← SlashAction.slash_mul]
  change restrictH F ∣[-(r:ℤ)] (s*t) = _
  rw [show s*t = (s*t*s⁻¹)*s by group,SlashAction.slash_mul,h _ hg]

/-- Principal level, smoothness and the shadow equation, finite polar
parts with arbitrary complex coefficients, and cuspidality of the shadow. -/
structure Maass (M r : ℕ) (F G : ℂ → ℂ) : Prop extends WithShadow r F G where
  level : 0 < M
  invariant : ∀ g ∈ CongruenceSubgroup.Gamma M, restrictH F ∣[-(r:ℤ)] g = restrictH F
  growth : Polar ⊤ (-(r:ℤ)) (restrictH F)
  vanishes : ∀ g : Change, IsZeroAtImInfty (restrictH G ∣[((r+2:ℕ):ℤ)] g)

theorem Maass.cusp (h : Maass M r F G) (g : Change) :
    ∃ d, CuspGrowth M d r F G g := by
  obtain ⟨d,hd⟩ := clear_polar h.level (h.growth g)
  rw [← acted_eq] at hd
  refine ⟨d,by exact_mod_cast h.level,principal_period h.invariant g,hd,?_⟩
  rw [cuspShadow_eq]
  exact h.vanishes g

theorem Maass.bol_invariant (h : Maass M r F G) :
    Invariant (CongruenceSubgroup.Gamma M) (r+2) (bol r F) :=
  fun g hg => h.toWithShadow.bol_modular (h.invariant g hg)

theorem Maass.weak (h : Maass M r F G) (g : Change) :
    AtCuspMeromorphic (differentiated r F g) ∧
      ∃ d, Expansion M d (differentiated r F g) ∧ entry M d (differentiated r F g) d = 0 := by
  obtain ⟨d,c⟩ := h.cusp g
  have he := c.expansion h.toWithShadow
  exact ⟨he.meromorphic,d,he,c.zero_constant h.toWithShadow⟩

theorem Maass.polar (h : Maass M r F G) (K : IntermediateField ℚ ℂ) :
    Polar K ((r+2:ℕ):ℤ) (restrictH (bol r F)) ↔ Polar K (-(r:ℤ)) (restrictH F) := by
  apply h.toWithShadow.polar_iff _ K
  intro s
  refine ⟨M,?_⟩
  simpa using h.cusp s

end Jet

end MockCoefficients
