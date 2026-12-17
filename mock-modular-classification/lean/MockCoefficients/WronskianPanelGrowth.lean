module

public import MockCoefficients.WronskianThetaGrowth

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Arcs Jet Monodromy Minors UpperHalfPlane
open scoped Matrix MatrixGroups Modular ModularForm
variable {B : ℝ} {H : ℂ → ℂ}

theorem panel_growth (hb : 0 ≤ B) (g : Change)
    (h : OnStrips (-B) (fun z => H (g • z : ℍ))) (a b s n L k : ℕ) {j m : ℕ}
    (hj : j ≤ m) :
    OnStrips (-(m*B+1)) (panel H a b j s n L ∣[(k:ℤ)] g) := by
  have ht := ((slow_twist g n L).mul (slow_basic g a b s)).mul (slow_factor g k)
  have hh := (ht (-1) (by norm_num)).mul (h.power j)
  have he : (panel H a b j s n L ∣[(k:ℤ)] g) = fun z : ℍ =>
      twistPart n L (g • z) * basicValue a b s (g • z) * actionFactor g k z *
        H (g • z : ℍ) ^ j := by
    funext z
    rw [moved_weight,panel,mul_right_comm]
  rw [he]
  apply hh.weaken
  linarith [mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ m by exact_mod_cast hj) hb]

theorem window_growth {K : Type} [Field K] (σ : K →+* ℂ) (r : ℕ)
    (hb : 0 ≤ B) (h : ∀ g : Change, OnStrips (-B) (fun z => H (g • z : ℍ))) :
    WindowGrowth σ r H := by
  intro m
  refine ⟨4*m*B+1,by positivity,fun L c g => ?_⟩
  let k := 6*(r*(4*m))+2*L
  have he : (contractRows σ c (windows H r m L) ∣[(k:ℤ)] g) =
      fun z => ∑ i, σ (c i) * ((windows H r m L i ∣[(k:ℤ)] g) z) := by
    funext z
    simp only [moved_weight,contractRows,Finset.sum_mul,mul_assoc]
  rw [he]
  apply strips_sum univ (fun i z => σ (c i) * ((windows H r m L i ∣[(k:ℤ)] g) z))
  intro i
  have hd := (panel_growth hb g (h g) (baseIndex i.1) (slopeIndex i.1) (r*(4*m))
    i.2.val L k (height_bound i.1)).scale (σ (c i))
  push_cast at hd
  exact hd

end Wronskian
end MockCoefficients
