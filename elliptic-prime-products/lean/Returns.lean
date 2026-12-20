module

public import Centers
public import Kernel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
noncomputable section
namespace PrimeBands
open MeasureTheory Real Filter Set

theorem UnitBound.mono {f : ℝ → ℝ} {A B : ℝ} (h : UnitBound f A) (hab : A ≤ B) :
    UnitBound f B := fun a b hl => ⟨(h a b hl).1,(h a b hl).2.trans hab⟩

theorem UnitBound.shift {f : ℝ → ℝ} {A : ℝ} (h : UnitBound f A) (q : ℝ) :
    UnitBound (fun t => f (q+t)) A := by
  intro a b hab
  have hq := h (q+a) (q+b) (by linarith)
  have hp := measurePreserving_add_left volume q
  have he : MeasurableEmbedding (fun x => q+x) := (Homeomorph.addLeft q).measurableEmbedding
  have eq : (fun x => q+x) ⁻¹' Ioc (q+a) (q+b) = Ioc a b := by ext; simp
  rw [SqBound,← eq,hp.setIntegral_preimage_emb he (fun x => f x^2)]
  exact ⟨(hp.integrableOn_comp_preimage he).mpr hq.1,hq.2⟩

theorem UnitBound.combine {f g h : ℝ → ℝ} {A B : ℝ}
    (hf : UnitBound f A) (hg : UnitBound g B) (hm : Measurable h)
    (hp : ∀ t, h t ^ 2 ≤ 2 * (f t ^ 2 + g t ^ 2)) : UnitBound h (2*(A+B)) := by
  intro a b hab
  obtain ⟨hi,ha⟩ := hf a b hab
  obtain ⟨hj,hb⟩ := hg a b hab
  have hk : IntegrableOn (fun t => 2 * (f t ^ 2 + g t ^ 2)) (Ioc a b) :=
    (hi.add hj).const_mul 2
  have hh : IntegrableOn (fun t => h t ^ 2) (Ioc a b) :=
    hk.mono_nonneg (hm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hp)
  refine ⟨hh,(integral_mono hh hk hp).trans ?_⟩
  rw [integral_const_mul,integral_add hi hj]
  linarith

theorem NearTurn.distance {T γ : ℝ} {q : ℕ} (h : NearTurn T γ q) :
    ‖phase γ q - 1‖ ≤ 2*π*γ/T := by
  obtain ⟨k,hk⟩ := h
  have h1 : Complex.exp (Complex.I * ↑(γ*q-k*(2*π))) = phase γ q := by
    rw [Complex.ofReal_sub,mul_sub,Complex.exp_sub]
    have h2 : Complex.I * ↑((k:ℝ)*(2*π)) = k*(2*(π:ℂ)*Complex.I) := by push_cast; ring
    rw [h2,Complex.exp_int_mul_two_pi_mul_I,div_one,mul_comm,phase]
  rw [← h1]
  exact norm_exp_I_mul_ofReal_sub_one_le.trans (by rw [norm_eq_abs]; exact hk)

def arcError (γ : ℕ → ℝ) (q : ℕ) (i : ℕ) : ℂ :=
  ↑(2/γ i) * (phase (γ i) q - 1)

theorem arcError_size {T : ℝ} {γ : ℕ → ℝ} {i q : ℕ}
    (hg : 0 < γ i) (ht : 0 < T) (h : NearTurn T (γ i) q) :
    ‖arcError γ q i‖ ≤ 4*π/T := by
  rw [arcError,norm_mul,Complex.norm_real,norm_eq_abs,abs_of_pos (by positivity : 0 < 2/γ i)]
  exact (mul_le_mul_of_nonneg_left h.distance (by positivity : 0 ≤ 2/γ i)).trans
    (le_of_eq (by field_simp; ring))

theorem truncation_diff (γ : ℕ → ℝ) (s : Finset ℕ) (q : ℕ) (t : ℝ) :
    truncation γ s (q+t) - truncation γ s t = (packet γ (arcError γ q) s t).im := by
  rw [truncation,truncation,← Finset.sum_sub_distrib,packet,Complex.im_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [arcError,mul_assoc,sub_mul,one_mul,← phase_add,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.sub_im]
  simp only [wave,phase,Complex.exp_ofReal_mul_I_im]
  ring

/-- Finite return estimate with the exact phase tolerances used for the cells. -/
theorem finite_return {γ : ℕ → ℝ} (s : Finset ℕ) (q : ℕ) {T L W : ℝ}
    (hg : ∀ i, 0 < γ i) (ht : 0 < T) (hw : 0 ≤ W) (ht1 : 1 ≤ T)
    (hc : s.card ≤ L*T*log T)
    (hz : ∀ i ∈ s, ∑ j ∈ s, weight (γ i-γ j) ≤ W*log T)
    (hn : ∀ i ∈ s, NearTurn T (γ i) q) :
    UnitBound (fun t => truncation γ s (q+t) - truncation γ s t)
      ((exp 1 * 2 * (4*π)^2 * L * W) * eps T ^ 2) := by
  simp_rw [truncation_diff]
  apply (packet_bound γ (arcError γ q) s).mono
  have hb (i) (hi : i ∈ s) :
      ‖arcError γ q i‖^2 * (∑ j ∈ s, weight (γ i-γ j)) ≤ (4*π/T)^2 * (W * log T) :=
    mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (arcError_size (hg i) ht (hn i hi)) _)
      (hz i hi) (Finset.sum_nonneg fun _ _ => (weight_pos _).le) (sq_nonneg _)
  have hl := mul_nonneg hw (log_nonneg ht1)
  have h := Finset.sum_le_sum hb
  rw [Finset.sum_const,nsmul_eq_mul] at h
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_right hc (by positivity))) (by norm_num : (0:ℝ) ≤ 2))
    (exp_pos 1).le).trans ?_
  rw [eps,div_pow,div_pow,sq_sqrt ht.le]
  exact le_of_eq (by field_simp)

def returnConstant (A L W : ℝ) := 2 * (2*(A+A)+exp 1*2*(4*π)^2*L*W)

/-- The two omitted tails and the finite phase error. -/
theorem common_return {γ : ℕ → ℝ} {U : ℝ → ℝ} (s : Finset ℕ) (q : ℕ) {T L W A : ℝ}
    (hg : ∀ i, 0 < γ i) (ht : 0 < T) (hw : 0 ≤ W) (ht1 : 1 ≤ T)
    (hc : s.card ≤ L*T*log T)
    (hz : ∀ i ∈ s, ∑ j ∈ s, weight (γ i-γ j) ≤ W*log T)
    (hn : ∀ i ∈ s, NearTurn T (γ i) q) (hm : Measurable U)
    (htail : UnitBound (fun t => U t - truncation γ s t) (A * eps T^2)) :
    UnitBound (fun t => U (q+t) - U t) (returnConstant A L W * eps T^2) := by
  let f := fun t => U t - truncation γ s t
  have hf : Measurable f := by unfold f truncation wave; fun_prop
  have h := (htail.shift q).combine htail (h := fun t => f (q+t) - f t) (by fun_prop)
    (fun t => by change (f (q+t) - f t)^2 ≤ 2*(f (q+t)^2+f t^2); nlinarith [sq_nonneg (f (q+t)+f t)])
  have hp := finite_return s q hg ht hw ht1 hc hz hn
  refine (h.combine hp (h := fun t => U (q+t) - U t) (by fun_prop) ?_).mono (le_of_eq ?_)
  · intro t
    unfold f
    nlinarith [sq_nonneg (U (q+t) - U t - 2*(truncation γ s (q+t) - truncation γ s t))]
  · unfold returnConstant
    ring

end PrimeBands
