module

public import MockCoefficients.ThetaLinear
public import MockCoefficients.MinorDisk
public import MockCoefficients.MinorRadius
public import MockCoefficients.MinorFamily

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Monodromy
open Polynomial Finset Function
open scoped Classical

open Arcs Jet CongruenceSubgroup
open OAI.NumberTheory.Transcendence.MumfordTate.CForms
open scoped Matrix MatrixGroups Modular ModularForm

variable {M r : ℕ} {Γ : Subgroup Change} {A : Change → TensorIndex r → ℂ}

open Minors UpperHalfPlane PowerSeries
variable {K ι : Type} [Field K] {ρ : ℂ} {w L : ℕ}

def growthBase (ρ : ℂ) (w : ℕ) : ℝ := (2*(1-‖ρ^w‖)⁻¹)^4

theorem base_ge (hw : w ≠ 0) (hl : ‖ρ‖ < 1) : 1 ≤ growthBase ρ w := by
  have h : ‖ρ ^ w‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hl hw
  apply one_le_pow₀
  rw [← div_eq_mul_inv,le_div_iff₀ (sub_pos.mpr h)]
  linarith [norm_nonneg (ρ^w)]

theorem mass_x (σ : K →+* ℂ) (hl : ‖ρ‖ < 1) : Mass σ ρ PowerSeries.X 1 := by
  have he : HasSum (size σ ρ PowerSeries.X) ‖ρ‖ := by
    refine (hasSum_ite_eq (1:ℕ) ‖ρ‖).congr_fun ?_
    intro n
    by_cases hn : n = 1 <;> simp [size,PowerSeries.coeff_X,hn]
  exact ⟨he.summable,he.tsum_eq.le.trans hl.le⟩

theorem basic_disk (σ : K →+* ℂ) (hρ : 0 < ‖ρ‖) (hl : ‖ρ‖ < 1) (a b s : ℕ) :
    Summable (size σ ρ (basicFactor K a b s)) := by
  obtain ⟨z,rfl⟩ := unit_parameter 2 (by norm_num) hρ hl
  exact ((basic_expands σ a b s) z).summable.norm

theorem mass_weight (σ : K →+* ℂ) (hw : w ≠ 0) (hl : ‖ρ‖ < 1) {n : ℕ} (hn : n ≤ L)
    {a b s : ℕ} {U : ℝ} (hu : Mass σ (ρ^w) (basicFactor K a b s) U) (l : ℕ) :
    Mass σ ρ (weightSeries K hw a b s n L l) (growthBase ρ w ^ L * U) := by
  have he : ‖ρ ^ w‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hl hw
  have h := (((twist_mass σ _ he hn).mul hu).reindex hw).mul ((mass_x σ hl).pow (2*l))
  rwa [one_pow,mul_one] at h

theorem uniform_mass {α : Type} [Finite α] (σ : α → K →+* ℂ) (f : α → PowerSeries K)
    (h : ∀ i, Summable (size (σ i) ρ (f i))) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ i, Mass (σ i) ρ (f i) U := by
  obtain ⟨U,hU⟩ := (Set.finite_range (fun i => ∑' n, size (σ i) ρ (f i) n)).bddAbove
  exact ⟨max U 1,le_max_right ..,fun i => ⟨h i,
    (hU (Set.mem_range_self i)).trans (le_max_left ..)⟩⟩

end Monodromy
end MockCoefficients
