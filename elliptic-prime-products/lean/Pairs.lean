module
public import Deviation
@[expose] public section
noncomputable section
namespace PrimeBands
open Real Filter Set MeasureTheory

theorem recover {n : ℕ} (F : Fin n → Inputs) {M q : ℕ} {η v : ℝ}
    (h : Accurate (fun i => (F i).curve.toData) M q (1/16) v)
    (u : volume {w ∈ widths M | ¬ Accurate (fun i => (F i).curve.toData) M q (1/16) w} ≤
      ENNReal.ofReal (radius M / 2 * η)) :
    Recovered F M q v ∧ volume {w ∈ Icc (radius M / 2) (radius M) | ¬ Recovered F M q w} ≤
      ENNReal.ofReal (radius M / 2 * η) := by
  refine ⟨fun i s p hp => (h i s p hp).2,le_trans (measure_mono_ae ?_) u⟩
  filter_upwards [Ioc_ae_eq_Icc (a:=radius M/2) (b:=radius M) (μ:=volume)] with w hw
  intro h'
  exact ⟨hw.mpr h'.1,fun a => h'.2 fun i s p hp => (a i s p hp).2⟩

theorem pairs {n : ℕ} (F : Fin n → Inputs) {η : ℝ} (he : 0 < η) (he' : η ≤ 1/4) :
    ∀ᶠ L : ℝ in atTop, ∀ t ∈ Ioc (offset L) (2*offset L), ∀ Q : Finset ℕ,
      exp ((1-η)*exp L) ≤ Q.card →
      (∀ q ∈ Q, 2*exp (exp L/2) ≤ q ∧ (q:ℝ)+1 ≤ exp (exp L) ∧
        Peak (fun i => (F i).curve) q t (offset L) 1) →
      Crossings F (exp (exp (exp L))) η t Q := by
  have hall := eventually_all.mpr (fun i => peak_cross (F i) he he')
  filter_upwards [heights (C:=1) le_rfl,hall] with L h hpeak t ht Q hc hq
  have hp := h.2.2.2.2.2
  have ht' : 0 < t := hp.1.trans ht.1
  simp only [Crossings,Triple,log_exp]
  refine ⟨ht',hc,?_⟩
  intro q hmem
  obtain ⟨ha,hb,hc'⟩ := hq q hmem
  have hq' : 0 < (q:ℝ) := by linarith [exp_pos (exp L/2)]
  have hu : t ≤ 1/4 := ht.2.trans hp.2
  refine ⟨by exact_mod_cast hq',?_,exp_lt_exp.mpr (by linarith),exp_le_exp.mpr (by linarith),
    ?_,fun i s => hpeak i q ha hb t ht s (hc' i s)⟩
  · rw [← exp_half,exp_le_exp]
    linarith [one_le_exp_iff.mpr (show 0 ≤ exp L/2 by positivity)]
  · rw [← exp_sub,show (q:ℝ)+t-(q-t)=2*t by ring]
    have hb' := abs_exp_sub_one_le (x:=2*t) (by rw [abs_of_pos (by positivity)]; linarith)
    rw [abs_of_pos (by positivity : 0 < 2*t)] at hb'
    have hh := ht.2
    unfold offset at hh
    rw [mul_div_assoc]
    linarith [le_abs_self (exp (2*t)-1)]

end PrimeBands
