module

public import MockCoefficients.ShadowDecay

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Jet
open Complex Projection Filter Function MeasureTheory Metric
open scoped ComplexConjugate Topology ContDiff Classical


open UpperHalfPlane hiding I
open Arcs Coordinates
open scoped Modular ModularForm MatrixGroups

variable {F G : ℂ → ℂ} {M r : ℕ} {z : ℂ}

/-- The weight -r hyperbolic Laplace operator in Wirtinger coordinates. -/
def laplace (r : ℕ) (F : ℂ → ℂ) (z : ℂ) :=
  -4 * (z.im:ℂ)^2 * dz (db F) z - 2 * I * r * z.im * db F z

theorem laplace_zero (hz : z ∈ upper) :
    laplace r F z = 0 ↔ delta z * dz (db F) z = r * db F z := by
  have hn : (z.im:ℂ) ≠ 0 := by exact_mod_cast (show 0 < z.im from hz).ne'
  have he : laplace r F z =
      (2*I*z.im) * (delta z * dz (db F) z - r * db F z) := by
    rw [laplace,delta_eq]
    ring_nf
    simp [I_sq]
    ring
  rw [he,mul_eq_zero,or_iff_right (by exact mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hn),
    sub_eq_zero]

theorem xi_real (r : ℕ) (hz : z ∈ upper) (hf : ContDiffAt ℝ ∞ F z) :
    DifferentiableAt ℝ (xi r F) z := by
  have hn : (z.im:ℂ) ≠ 0 := by exact_mod_cast (show 0 < z.im from hz).ne'
  rw [show xi r F = fun u => 2 * I * ((u.im:ℂ)^r)⁻¹ * conj (db F u)
    from funext (xi_db r F)]
  have hh : DifferentiableAt ℝ (fun u : ℂ => (u.im:ℂ)) z :=
    ofRealCLM.differentiableAt.comp z imCLM.differentiableAt
  exact ((differentiableAt_const _).mul ((hh.pow r).inv (pow_ne_zero _ hn))).mul
    (conjCLE.differentiableAt.comp z ((smooth_diff hf I).differentiableAt (by simp)))

theorem dz_conj_real (hg : DifferentiableAt ℝ G z) :
    dz (fun u => conj (G u)) z = conj (db G z) := by
  have hh := conjCLE.hasFDerivAt.comp z hg.hasFDerivAt
  unfold dz db diff
  erw [hh.fderiv]
  simp [map_ofNat]

theorem harmonic_xi (hz : z ∈ upper) (hf : ContDiffAt ℝ ∞ F z)
    (he : laplace r F z = 0) : DifferentiableAt ℂ (xi r F) z := by
  have hg := xi_real r hz hf
  apply holo_of_db_zero hg
  have hn : delta z ≠ 0 := by
    rw [delta_eq]
    exact mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero)
      (by exact_mod_cast (show 0 < z.im from hz).ne')
  have ha : amp r ≠ 0 := div_ne_zero (div_ne_zero I_ne_zero two_ne_zero)
    (pow_ne_zero _ (mul_ne_zero two_ne_zero I_ne_zero))
  let G := xi r F
  have hm : db F =ᶠ[𝓝 z] (fun u => amp r * (delta u ^ r * conj (G u))) :=
    (upper_open.eventually_mem hz).mono fun _ hu => db_shadow hu rfl
  have hd := (deriv_delta z).differentiableAt
  have hc : DifferentiableAt ℝ (fun u => conj (G u)) z := conjCLE.differentiableAt.comp z hg
  have hq := (laplace_zero hz).mp he
  have h₁ : dz (db F) z = dz (fun u => amp r * (delta u ^ r * conj (G u))) z :=
    diff_congr hm _
  have h₂ : diff (-I) delta z = 1 := dz_delta z
  have h₃ : diff (-I) (fun u => conj (G u)) z = conj (db G z) := dz_conj_real hg
  rw [h₁,hm.eq_of_nhds,dz,diff_const_mul (F := fun u => delta u ^ r * conj (G u)) ((hd.pow r).mul hc),diff_mul (F := fun u => delta u ^ r) (hd.pow r) hc,
    diff_pow hd,h₂,h₃] at hq
  have hpow : delta z * (r * delta z ^ (r-1)) = (r:ℂ) * delta z ^ r := by
    cases r with
    | zero => simp
    | succ n => rw [Nat.succ_sub_one,pow_succ]; ring
  have hk : delta z * amp r * delta z ^ r * conj (db G z) = 0 := by
    linear_combination hq - amp r * conj (G z) * hpow
  exact (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp
    ((mul_eq_zero.mp hk).resolve_left (mul_ne_zero (mul_ne_zero hn ha) (pow_ne_zero _ hn)))

theorem maass_of_growth (hs : ∀ z ∈ upper, ContDiffAt ℝ ∞ F z)
    (hh : ∀ z ∈ upper, laplace r F z = 0)
    (hm : 0 < M)
    (hi : ∀ g ∈ CongruenceSubgroup.Gamma M, restrictH F ∣[-(r:ℤ)] g = restrictH F)
    (hp : Polar ⊤ (-(r:ℤ)) (restrictH F)) :
    Maass M r F (xi r F) := by
  have h : WithShadow r F (xi r F) := ⟨hs,fun _ hz => harmonic_xi hz (hs _ hz) (hh _ hz),
    fun _ _ => rfl⟩
  refine ⟨h,hm,hi,hp,fun g => ?_⟩
  rw [← cuspShadow_eq]
  apply (h.acted g).decay (K := ⊤)
  rw [acted_eq]
  exact hp g

end Jet
end MockCoefficients
