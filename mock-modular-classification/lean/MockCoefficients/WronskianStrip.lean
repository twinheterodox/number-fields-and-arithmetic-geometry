module

public import MockCoefficients.WronskianDecay

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Arcs Jet UpperHalfPlane Asymptotics Filter ModularForm ModularGroup
open scoped Matrix MatrixGroups Modular ModularForm
variable {F : ℍ → ℂ}

def center (z : ℍ) := T ^ (-⌊z.re⌋) • z

def vertical : Filter ℍ := Filter.map center atImInfty

theorem center_im (z : ℍ) : (center z).im = z.im := im_T_zpow_smul z _

theorem center_re (z : ℍ) : 0 ≤ (center z).re ∧ (center z).re < 1 := by
  rw [center,re_T_zpow_smul,Int.cast_neg]
  constructor <;> linarith [Int.floor_le z.re,Int.lt_floor_add_one z.re]

theorem vertical_le : vertical ≤ atImInfty := by
  intro s hs
  obtain ⟨A,hA⟩ := (atImInfty_mem s).mp hs
  change center ⁻¹' s ∈ atImInfty
  exact (atImInfty_mem _).mpr ⟨A,fun z hz => hA _ (hz.trans (center_im z).ge)⟩

theorem fixed_center {k : ℤ} (h : ∀ g : Change, F ∣[k] g = F) (z : ℍ) :
    F (center z) = F z := by
  have he := congrFun (h (T ^ (-⌊z.re⌋))) z
  rw [SL_slash_apply,ModularGroup.denom_apply,coe_T_zpow] at he
  simpa [center] using he

theorem vertical_bound (k : ℕ) (hi : ∀ g : Change, (F^12) ∣[(12:ℤ)*(k:ℤ)] g = F^12)
    {d : ℝ} (h : Decay vertical d F) (hd : (k:ℝ)+1 ≤ 12*d) :
    IsBoundedAtImInfty (F^12 / discriminant^(k+1)) := by
  have he := bounded_ratio vertical_le h hd
  have hh (z : ℍ) : (F^12 / discriminant^(k+1)) (center z) =
      (F^12 / discriminant^(k+1)) z := by
    rw [Pi.div_apply,Pi.div_apply,fixed_center hi,Pi.pow_apply,Pi.pow_apply,Pi.pow_apply]
    rw [fixed_center (F := discriminant) (k := 12) (fun g =>
      SlashInvariantForm.slash_action_generators_SL2Z discriminant_S_invariant
        discriminant_T_invariant g)]
  obtain ⟨C,hC⟩ := isBigO_iff.mp he
  apply IsBigO.of_bound C
  rw [vertical,eventually_map] at hC
  filter_upwards [hC] with z hz
  rw [hh] at hz
  exact hz

end Wronskian
end MockCoefficients
