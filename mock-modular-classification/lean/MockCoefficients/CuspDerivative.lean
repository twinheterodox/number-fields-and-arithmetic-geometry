module

public import MockCoefficients.HolomorphicPart

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function

namespace Jet
open Complex Projection Filter Arcs
open UpperHalfPlane hiding I
open scoped ComplexConjugate Topology ContDiff Classical Matrix MatrixGroups Modular ModularForm

variable {F G : ℂ → ℂ} {w : ℝ} {r d : ℕ} {g : Change}

def CuspGrowth (w : ℝ) (d r : ℕ) (F G : ℂ → ℂ) (g : Change) :=
  CuspData w d (acted g r F) (cuspShadow g r G)

def atCoeff (w : ℝ) (d r : ℕ) (F G : ℂ → ℂ) (g : Change) :=
  coeff w d r (acted g r F) (cuspShadow g r G)

def differentiated (r : ℕ) (F : ℂ → ℂ) (g : Change) :=
  restrictH (bol r F) ∣[((r+2:ℕ):ℤ)] g

theorem CuspGrowth.series (c : CuspGrowth w d r F G g) (h : WithShadow r F G) :
    FourierAt w d (bol r (acted g r F))
      (fun n => (((n:ℂ)-d)/w)^(r+1) * atCoeff w d r F G g n) :=
  CuspData.bol_series c (h.acted g)

theorem CuspGrowth.expansion (c : CuspGrowth w d r F G g) (h : WithShadow r F G) :
    Expansion w d (differentiated r F g) := by
  rw [differentiated,← h.bol_slash]
  exact (c.series h).expansion

theorem CuspGrowth.derivative_coeff (c : CuspGrowth w d r F G g) (h : WithShadow r F G) (n : ℕ) :
    entry w d (differentiated r F g) n =
      (((n:ℂ)-d)/w)^(r+1) * atCoeff w d r F G g n := by
  rw [differentiated,← h.bol_slash]
  exact (c.series h).coeff n

theorem CuspGrowth.zero_constant (c : CuspGrowth w d r F G g) (h : WithShadow r F G) :
    entry w d (differentiated r F g) d = 0 := by
  rw [c.derivative_coeff h]
  simp

theorem CuspGrowth.positive (c : CuspGrowth w d r F G g) (h : WithShadow r F G) (n : ℕ) :
    entry w d (differentiated r F g) (n+1+d) =
      (((n:ℂ)+1)/w)^(r+1) * atCoeff w d r F G g (n+1+d) := by
  rw [c.derivative_coeff h]
  push_cast
  rw [add_sub_cancel_right]

/-- The sum starts at the negative index -d. The factor at n = d
vanishes since r+1 is positive, with no condition on the input constant. -/
theorem CuspGrowth.eq_der (c : CuspGrowth w d r F G g) (h : WithShadow r F G) (u : ℍ) :
    HasSum (fun n : ℕ => (((n:ℂ)-d)/w)^(r+1) * atCoeff w d r F G g n *
      exp (scale * ((n:ℂ)-d) * u / w)) (differentiated r F g u) := by
  have he := c.expansion h
  have hs := (hasSum_qExpansion he.width he.per he.hol he.bdd u).div_const
    (Periodic.qParam w u ^ d)
  rw [clear,mul_div_cancel_left₀ _ (pow_ne_zero d (Periodic.qParam_ne_zero _))] at hs
  refine hs.congr_fun fun n => ?_
  rw [← c.derivative_coeff h,entry,smul_eq_mul,mul_div_assoc _ (Periodic.qParam w u ^ n),Periodic.qParam,
    ← exp_nat_mul,← exp_nat_mul,← exp_sub]
  unfold scale
  congr 2
  ring

theorem CuspGrowth.weak (c : CuspGrowth w d r F G g) (h : WithShadow r F G) :
    AtCuspMeromorphic (differentiated r F g) ∧ entry w d (differentiated r F g) d = 0 :=
  ⟨(c.expansion h).meromorphic,c.zero_constant h⟩

theorem CuspGrowth.polar_iff {q : ℚ} (c : CuspGrowth q d r F G g)
    (h : WithShadow r F G) (K : IntermediateField ℚ ℂ) :
    Coordinates.Over K (restrictH F ∣[-(r:ℤ)] g) ↔
      ∀ n < d, atCoeff q d r F G g n ∈ K := by
  rw [← acted_eq]
  have ht := CuspData.tail c (h.acted g)
  apply Coordinates.over_with_remainder (CuspData.expansion c (h.acted g))
  change IsBoundedAtImInfty (restrictH (acted g r F - (acted g r F - _)))
  rw [sub_sub_cancel]
  exact ZeroAtFilter.boundedAtFilter ht.zero

theorem derivative_factor_mem {q : ℚ} (hq : 0 < (q:ℝ)) {n d : ℕ} (hne : n ≠ d)
    (r : ℕ) (x : ℂ) (K : IntermediateField ℚ ℂ) :
    (((n:ℂ)-d)/(q:ℝ))^(r+1) * x ∈ K ↔ x ∈ K := by
  have hq' : ((q:ℝ):ℂ) ≠ 0 := ofReal_ne_zero.mpr hq.ne'
  have hn : (n:ℂ)-d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have hw : ((q:ℝ):ℂ) ∈ K := by
    push_cast
    exact SubfieldClass.ratCast_mem K q
  have hm := pow_mem (K.div_mem (K.sub_mem (natCast_mem K n) (natCast_mem K d)) hw) (r+1)
  refine ⟨fun hx => ?_,K.mul_mem hm⟩
  simpa only [mul_div_cancel_left₀ _ (pow_ne_zero (r+1) (div_ne_zero hn hq'))] using K.div_mem hx hm

theorem CuspGrowth.over_iff {q : ℚ} (c : CuspGrowth q d r F G g)
    (h : WithShadow r F G) (K : IntermediateField ℚ ℂ) :
    Coordinates.Over K (differentiated r F g) ↔
      Coordinates.Over K (restrictH F ∣[-(r:ℤ)] g) := by
  rw [Coordinates.over_expansion (c.expansion h),c.polar_iff h]
  refine forall_congr' fun n => forall_congr' fun hn => ?_
  rw [c.derivative_coeff h,derivative_factor_mem (c.expansion h).width hn.ne]

theorem WithShadow.polar_iff (h : WithShadow r F G)
    (hc : ∀ s : Change, ∃ q : ℚ, ∃ m : ℕ, CuspGrowth q m r F G s)
    (K : IntermediateField ℚ ℂ) :
    Coordinates.Polar K ((r+2:ℕ):ℤ) (restrictH (bol r F)) ↔
      Coordinates.Polar K (-(r:ℤ)) (restrictH F) := by
  refine forall_congr' fun s => ?_
  obtain ⟨_,_,c⟩ := hc s
  exact c.over_iff h K

end Jet

end MockCoefficients
