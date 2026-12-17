module

public import MockCoefficients.FrameHeight

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Arcs Jet Wronskian Monodromy UpperHalfPlane CongruenceSubgroup ModularGroup
open scoped Matrix MatrixGroups Modular ModularForm
variable {N b k : ℕ} {f : ℂ → ℂ}

theorem Scalar.clear_period (h : Scalar (Gamma N) k b f) (u : ℂ) (hu : u ∈ upper) :
    f (u+(↑(2*N:ℝ):ℂ)) = f u := by
  have ht : ModularGroup.T ^ ((2*N:ℕ):ℤ) ∈ Gamma N := by
    have hd : (N:ℤ) ∣ ((2*N:ℕ):ℤ) := by rw [Nat.cast_mul]; exact dvd_mul_left _ _
    simpa only [Int.natAbs_natCast] using ModularGroup_T_pow_mem_Gamma _ _ hd
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using translate_period (h.invariant _ ht) u hu

theorem Scalar.clear_bound (h : Scalar (Gamma N) k b f) (hN : 0 < N) :
    IsBoundedAtImInfty (Arcs.clear (2*N) (pole N b) (restrictH f)) := by
  obtain ⟨C,A,hA⟩ := h.bound 1 (b+1) (by linarith) (2*N)
  apply isBoundedAtImInfty_iff.mpr
  refine ⟨C,A,fun z hz => ?_⟩
  obtain ⟨t,ht,hr⟩ := set_strip hN z
  have ht' : (N:ℤ) ∣ t := (dvd_mul_left _ _).trans ht
  have hp : ModularGroup.T ^ t ∈ Gamma N := by
    simpa only [Int.natAbs_natCast] using ModularGroup_T_pow_mem_Gamma _ _ ht'
  let u := ModularGroup.T ^ t • z
  have hf : f u = f z := by
    have he := h.transform _ hp z
    rw [den_eq,ModularGroup.denom_apply,ModularGroup.coe_T_zpow] at he
    simpa [u] using he
  have he : ‖f u‖ ≤ C * rate (-((b:ℝ)+1)) u := by
    simpa only [one_smul] using hA u (by rwa [show u.im = z.im from im_T_zpow_smul z t]) hr
  change ‖commonParam N z ^ (pole N b) * f z‖ ≤ _
  rw [← hf,← shifted_parameter N t z ht hN,norm_mul,norm_pow]
  apply (mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ ‖commonParam N u‖ ^ pole N b)).trans_eq
  rw [mul_left_comm,pole_norm hN,mul_one]

theorem Scalar.expansion (h : Scalar (Gamma N) k b f) (hN : 0 < N) :
    Expansion (2*N) (pole N b) (restrictH f) := by
  let H := fun z => Periodic.qParam (2*N) z ^ pole N b * f z
  refine ⟨by positivity,restrict_period (F := H) (w := (2*N:ℝ)) ?_,
    restrict_holo (F := H) ?_,h.clear_bound hN⟩
  · intro z hz
    simp only [H,shift_param (by positivity : 0 < (2*N:ℝ)),h.clear_period z hz]
  · intro z hz
    exact (mode_deriv _ _ z).differentiableAt.mul (h.holo z hz).differentiableAt

end FrameSpan
end MockCoefficients
