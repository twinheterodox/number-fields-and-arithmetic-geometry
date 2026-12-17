module

public import MockCoefficients.Centers

@[expose] public section
noncomputable section
namespace MockCoefficients
open Function


namespace Arcs.Charts
open Set Filter
open scoped Topology
variable {J : Type} (D : Charts J) {b δ x y : ℝ}

def altitude (j : J) (x y : ℝ) :=
  y / ((D.c j:ℝ)^2 * ((x-D.center j)^2 + y^2))

theorem altitude_pos (j : J) (hy : 0 < y) : 0 < D.altitude j x y :=
  div_pos hy (mul_pos (sq_pos_of_ne_zero (D.c_ne j)) (add_pos_of_nonneg_of_pos
    (sq_nonneg _) (sq_pos_of_pos hy)))

theorem gap (hb : 0 < b) (hd : δ ≤ b/2) (hy : 0 < y) (j : J)
    (hg : D.rate j = b ∨ D.rate j ≤ b-δ)
    (hout : D.rate j = b → y < |x - D.center j|) :
    D.μ j * D.altitude j x y ≤ (b-δ)/y := by
  have hv : 0 < b-δ := by linarith
  rw [show D.μ j * D.altitude j x y = D.rate j * y / ((x-D.center j)^2 + y^2) by
    simp only [altitude,rate,div_eq_mul_inv,mul_inv]; ring]
  rw [div_le_div_iff₀ (by positivity) hy,mul_assoc,← sq]
  rcases hg with h|h
  · have ht := hout h
    have he : y^2 ≤ (x - D.center j)^2 := by nlinarith [sq_abs (x-D.center j)]
    rw [h]
    nlinarith [mul_le_mul_of_nonneg_left he hv.le,
      mul_le_mul_of_nonneg_right hd (sq_nonneg y)]
  exact (mul_le_mul_of_nonneg_right h (sq_nonneg y)).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hv.le)

variable {k : ℕ} {M : ℝ} {H : ℂ → ℂ}

def Envelope (D : Charts J) (k : ℕ) (M : ℝ) (H : ℂ → ℂ) :=
  ∀ y : ℝ, 0 < y → y < 1/2 → ∀ x : ℝ, ∃ j,
    y^k * ‖line H y x‖ ≤ M * Real.exp (D.μ j * D.altitude j x y)

theorem gap_bound {m : ℕ} {α : Fin m → ℝ} {l : ℝ}
    (hb : 0 < b) (hd : δ ≤ b/2)
    (hg : ∀ j, D.rate j = b ∨ D.rate j ≤ b-δ)
    (hm : 0 ≤ M) (henv : D.Envelope k M H)
    (ho : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x ∈ remainder l α s, ∀ j,
      D.rate j = b → s^2 < |x - D.center j|) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x ∈ remainder l α s,
      (s^2)^k * ‖line H (s^2) x‖ ≤ M * Real.exp ((b-δ)/s^2) := by
  have hz : Tendsto (fun s : ℝ => s^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).pow 2
  filter_upwards [ho,self_mem_nhdsWithin,hz.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with s hs hs₀ hs₁
  intro x hx
  have hy := sq_pos_of_pos (show 0 < s from hs₀)
  obtain ⟨j,hj⟩ := henv _ hy hs₁ x
  exact hj.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (D.gap hb hd hy j (hg j) (hs x hx j))) hm)

end Arcs.Charts

end MockCoefficients
