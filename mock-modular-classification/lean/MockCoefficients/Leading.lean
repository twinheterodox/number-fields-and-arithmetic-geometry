module

public import MockCoefficients.Coordinates

@[expose] public section
noncomputable section
namespace MockCoefficients
open Function


namespace Arcs
open Complex Filter MeasureTheory Set
open UpperHalfPlane hiding I
open scoped Matrix Modular MatrixGroups ModularForm Topology Classical

namespace CuspData
variable {H : ℂ → ℂ} {k : ℕ} (D : CuspData k H)

theorem arc_altitude (g : Chart) (A : ℝ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ u ∈ zone s,
      A ≤ D.data.altitude g (D.data.center g + s^3*u) (s^2) := by
  have ht : Tendsto (fun s : ℝ => |A| * (D.data.c g:ℝ)^2 * 2 * s^2)
      (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (h.pow 2).const_mul (|A| * (D.data.c g:ℝ)^2 * 2)
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds zero_lt_one)] with s hs hu
  intro u h
  have hs' : 0 < s := hs
  have hc := sq_pos_of_ne_zero (D.data.c_ne g)
  have h₁ : (s^3*u)^2 ≤ (s^2)^2 := by
    have he : |s*u| ≤ 1 := h
    have hl : (s*u)^2 ≤ 1 := by nlinarith [sq_abs (s*u), abs_nonneg (s*u)]
    rw [show s^3*u = s^2*(s*u) by ring,mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) hl
  rw [Charts.altitude,add_sub_cancel_left]
  apply le_trans (le_abs_self A)
  rw [le_div_iff₀ (mul_pos hc (by positivity))]
  calc
    _ ≤ |A| * ((D.data.c g:ℝ)^2 * ((s^2)^2 + (s^2)^2)) := by gcongr
    _ = (|A| * (D.data.c g:ℝ)^2 * 2 * s^2) * s^2 := by ring
    _ ≤ s^2 := mul_le_of_le_one_left (sq_nonneg _) hu.le

theorem on_arc (g : Chart) (s u : ℝ) (hs : 0 < s) :
    D.adjust g * trim k H g.val (D.μ g.val)
      (g.val • point (D.data.center g+s^3*u) (s^2) (sq_pos_of_pos hs)) =
      amplitude k (D.data.rate g) (D.data.center g) s H u := by
  rw [D.normalized]
  have he : (point (D.data.center g+s^3*u) (s^2) (sq_pos_of_pos hs):ℂ) =
      (D.data.center g:ℂ) + (s:ℂ)^2 * (((s*u:ℝ):ℂ) + I) := by
    unfold point
    rw [coe_mk]
    push_cast
    ring
  rw [he,add_sub_cancel_left]
  rfl

theorem leading_term (g : Chart) :
    LocalTerm k (D.data.rate g) (D.data.center g) H (D.adjust g * D.a g.val) := by
  intro ε he
  have ht := Metric.tendsto_nhds.mp ((D.tends g.val).const_mul (D.adjust g)) ε he
  obtain ⟨A,hA⟩ := (atImInfty_mem _).mp ht
  filter_upwards [self_mem_nhdsWithin,D.arc_altitude g A] with s hs hu
  intro u h
  rw [← D.on_arc g s u hs,← dist_eq_norm]
  apply hA
  rw [D.im_chart]
  exact hu _ h

end CuspData
end Arcs


namespace Arcs
open Complex Filter MeasureTheory Set
open UpperHalfPlane hiding I
open scoped Matrix Modular MatrixGroups ModularForm Topology Classical

/-- A pole implies eventual nonvanishing on a progression. The pole rates
and the renormalized slash limits are local data at infinity. The choice
of dominant cusps and the estimates on and off the arcs follow from them. -/
theorem CuspData.progression {H : ℂ → ℂ} {k : ℕ} (D : CuspData k H)
    {a : ℕ → ℂ} (hf : ∀ l, Fourier H a l) :
    ∃ q r : ℕ, 0 < q ∧ ∀ᶠ n in atTop, n ≡ r [MOD q] → a n ≠ 0 := by
  obtain ⟨b,δ,hb,hd,hδ,he,hg⟩ := D.data.maximum
  obtain ⟨l,m,f,⟨i⟩,hi,hl,hr,ho⟩ := D.data.select hb he
  obtain ⟨q,hq,hu⟩ := D.data.common_period f
  obtain ⟨M,hm,hM⟩ := D.envelope
  have hC : (fun j => D.adjust (f j) * D.a (f j).val) ≠ 0 := by
    intro e
    have ht : 0 < D.data.rate (f i) := (hr i).symm ▸ hb
    have hp : 0 < D.μ (f i).val := by
      by_contra! hn
      exact ht.not_ge (div_nonpos_of_nonpos_of_nonneg hn (sq_nonneg _))
    exact mul_ne_zero (D.adjust_ne _) (D.leading _ hp) (congrFun e i)
  have hc (j) := D.leading_term (f j)
  simp_rw [hr] at hc
  exact pole_progression (horizontal D.continuous) (hf l) hb hi hl hq hu hC hc hd hm
    (D.data.gap_bound hb hδ hg hm hM ho)

end Arcs

end MockCoefficients
