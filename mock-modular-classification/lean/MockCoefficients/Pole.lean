module

public import MockCoefficients.Extraction

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


namespace Arcs
open Complex Filter MeasureTheory Set
open scoped Topology
variable {m : ℕ} {b δ M l : ℝ} {k : ℕ} {H : ℂ → ℂ} {a : ℕ → ℂ}
    {α : Fin m → ℝ} {C : Fin m → ℂ}

theorem height_right (hb : 0 < b) : Tendsto (height b) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨height_limit b,
    (eventually_gt_atTop 0).mono fun _ hn => height_pos hb hn⟩

/-- A limit uniform on the expanding interval |s u| ≤ 1. -/
def LocalTerm (k : ℕ) (b x : ℝ) (H : ℂ → ℂ) (c : ℂ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ u ∈ zone s, ‖amplitude k b x s H u - c‖ < ε

theorem LocalTerm.integral {x : ℝ} {c : ℂ} (h : LocalTerm k b x H c)
    (hc : Horizontal H) (hb : 0 < b) :
    Tendsto (fun n => major k b (height b n) (amplitude k b x (height b n) H))
      atTop (𝓝 (leading k b c)) := by
  refine major_limit k hb (height_limit b) ?_ ?_ (M := 1 + ‖c‖) ?_
  · exact (eventually_gt_atTop 0).mono fun _ hn => amplitude_cont hc (height_pos hb hn) _ _ _
  · intro u
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    have ht := ((height_limit b).mul_const u).abs
    filter_upwards [(height_right hb).eventually (h ε he),
      ht.eventually (gt_mem_nhds (by simp : |0*u| < 1))] with n hn hu
    rw [dist_eq_norm]
    exact hn _ hu.le
  filter_upwards [(height_right hb).eventually (h 1 zero_lt_one)] with n hn
  intro u hu
  exact (norm_le_norm_sub_add _ _).trans (add_le_add_left (hn u hu).le _)

theorem minor_from_gap (hb : 0 < b) (hd : 0 < δ) (hm : 0 ≤ M)
    (ho : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x ∈ remainder l α s,
      (s^2)^k * ‖line H (s^2) x‖ ≤ M * Real.exp ((b-δ)/s^2)) :
    Tendsto (fun n => minor (wave k n b (height b n) H) (height b n)
      (remainder l α (height b n))) atTop (𝓝 0) := by
  refine minor_limit hd hm (height_limit b)
    ((eventually_gt_atTop 0).mono fun _ hn => height_pos hb hn)
    (l := l) (fun _ => sdiff_subset) ?_
  filter_upwards [(height_right hb).eventually ho] with n hn
  intro x hx
  rw [norm_wave,mul_right_comm]
  refine (mul_le_mul_of_nonneg_right (hn _ hx) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← Real.exp_add,sub_div]
  ring_nf

theorem pole_progression {q : ℕ}
    (hh : Horizontal H) (hf : Fourier H a l) (hb : 0 < b)
    (hi : Injective α) (hl : ∀ i, α i ∈ Ioo l (l+1))
    (hq : 0 < q) (hr : ∀ i, ∃ t : ℤ, (q:ℝ)*α i = t)
    (hne : C ≠ 0) (hc : ∀ i, LocalTerm k b (α i) H (C i))
    (hd : 0 < δ) (hm : 0 ≤ M)
    (ho : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x ∈ remainder l α s,
      (s^2)^k * ‖line H (s^2) x‖ ≤ M * Real.exp ((b-δ)/s^2)) :
    ∃ q r : ℕ, 0 < q ∧ ∀ᶠ n in atTop, n ≡ r [MOD q] → a n ≠ 0 := by
  have hz : Injective (fun i => root (α i)) :=
    fun i j e => hi (root_distinct (hl i) (hl j) e)
  have hu (i) : root (α i) ^ q = 1 := (hr i).elim fun _ h => root_period h
  have hC : (fun i => leading k b (C i)) ≠ 0 := by
    intro he
    apply hne
    funext i
    by_contra h
    exact leading_ne k hb h (congrFun he i)
  refine nonvanishing (scale := fun n => scale k n b (height b n))
    hz hq hu hC (fun i => (hc i).integral hh hb) (minor_from_gap hb hd hm ho) ?_
  filter_upwards [eventually_gt_atTop 0,inside hl (height_limit b),
    separate hi (height_limit b)] with n hn h₁ h₂
  have hs := height_pos hb hn
  exact (extract hf hn hs).trans (partition k H hs (height_eq hb hn) h₁ h₂
    ((wave_cont hh hs k n b).integrableOn_Icc))

end Arcs

end MockCoefficients
