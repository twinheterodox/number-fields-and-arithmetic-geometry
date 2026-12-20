module

public import Products

@[expose] public section
noncomputable section
namespace PrimeBands
open MeasureTheory Real Filter Set
open scoped ComplexConjugate

theorem phase_norm (γ y : ℝ) : ‖phase γ y‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_add (γ y t : ℝ) : phase γ (y+t) = phase γ y * phase γ t := by
  unfold phase
  rw [mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem phase_negative (γ y : ℝ) : phase (-γ) y = conj (phase γ y) := by
  simp [phase,← Complex.exp_conj]

private theorem term_size {γ : ℝ} (hg : γ ≠ 0) (y : ℝ) :
    ‖term γ y‖ ≤ 3 * (1/γ^2) := by
  have hc : |γ| ≤ ‖1+(γ:ℂ)*Complex.I‖ := by
    simpa using Complex.abs_im_le_norm (1+(γ:ℂ)*Complex.I)
  have hn := norm_sub_le (2*phase γ (log 2)) 1
  rw [norm_mul,phase_norm,norm_one,Complex.norm_ofNat,mul_one] at hn
  unfold term
  rw [norm_mul,phase_norm,mul_one,norm_div,norm_mul,norm_mul,Complex.norm_I,
    mul_one,Complex.norm_real,norm_eq_abs,← mul_div_assoc,mul_one]
  refine div_le_div₀ (by norm_num) (by linarith) (by positivity) ?_
  simpa [← sq] using mul_le_mul_of_nonneg_left hc (abs_nonneg γ)

private theorem primitive_re {γ : ℝ} (hg : 0 < γ) (y : ℝ) :
    2*(phase γ y / (γ * Complex.I * (1 + γ * Complex.I))).re = primitive γ y := by
  simp only [primitive,phase,Complex.div_re,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,
    Complex.add_re,Complex.add_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
    mul_zero,mul_one,zero_mul,zero_add,sub_zero,zero_sub,add_zero]
  rw [show -(γ*γ)* -(γ*γ)+γ*γ = γ^2*(1+γ^2) by ring]
  field_simp
  ring

theorem term_pair {γ : ℝ} (hg : 0 < γ) (y : ℝ) :
    term γ y + term (-γ) y = ↑(harmonic γ y) := by
  have hn : term (-γ) y = conj (term γ y) := by
    simp [term,phase_negative,map_ofNat]
  have he : term γ y = 2*(phase γ (y+log 2)/(γ*Complex.I*(1+γ*Complex.I))) -
      phase γ y/(γ*Complex.I*(1+γ*Complex.I)) := by
    rw [term,phase_add]
    ring
  rw [hn,Complex.add_conj,he,Complex.sub_re,show ∀ z : ℂ, (2*z).re = 2*z.re by intro z; rw [two_mul,Complex.add_re,two_mul],
    harmonic,← primitive_re hg,← primitive_re hg]
  push_cast
  ring

/-- Absolute convergence before pairing, as well as equality with the real
coefficient obtained by the integral. -/
theorem signed_series {γ : ℕ → ℝ} (hg : ∀ i, 0 < γ i)
    (hs : Summable fun i => 1 / (γ i)^2) (y : ℝ) :
    Summable (fun i => ‖term (γ i) y‖ + ‖term (-γ i) y‖) ∧
    (∑' i, term (γ i) y) + (∑' i, term (-γ i) y) = ↑(correction γ y) := by
  have h : Summable fun i => term (γ i) y :=
    Summable.of_norm_bounded (hs.mul_left 3) (fun i => term_size (hg i).ne' y)
  have h' : Summable fun i => term (-γ i) y :=
    Summable.of_norm_bounded (hs.mul_left 3)
      (fun i => by simpa using term_size (neg_ne_zero.mpr (hg i).ne') y)
  refine ⟨h.norm.add h'.norm,?_⟩
  rw [← h.tsum_add h',correction,Complex.ofReal_tsum]
  exact tsum_congr fun i => term_pair (hg i) y

/-- Reduction to the sharp comparison, the truncation error and zero sums. -/
theorem mean_from_spectrum (E : LocalData) {C : ℝ} (hc : 0 < C) (r : ℕ)
    {U : ℝ → ℝ} {γ : ℕ → ℝ} {J : ℝ → Finset ℕ} {A H K : ℝ}
    (hg : ∀ i, 0 < γ i) (hs : Summable fun i => 1 / (γ i)^2)
    (hj : Tendsto J atTop atTop) (hu : Measurable U)
    (ha : 0 ≤ A) (hh : 0 ≤ H) (hk : 0 ≤ K)
    (hsize : ∀ T ≥ (1:ℝ), ∑ i ∈ J T, 2 / γ i ≤ T^2/π + H*T)
    (ht : ∀ T ≥ (1:ℝ), UnitBound (fun y => U y - truncation γ (J T) y) (A*T^2/exp T))
    (hsharp : Sharp E.product U C r K) : MeanLaw (ratio E.product C r) γ := by
  have hm := E.ratio_measurable C r
  have hp : ∀ x > 1, 0 < ratio E.product C r x := fun _ => E.ratio_pos hc r
  have hdec : Decay (scaled E.product C r) (π*(H+K+2)+1+A) := by
    apply exceptional_measure hh hk ha hsharp
    intro T hT
    refine ⟨truncation γ (J T), fun y => ?_, ht T hT⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (hsize T hT))
    apply Finset.sum_le_sum
    intro i _
    rw [wave,abs_div,abs_mul,abs_of_pos (hg i),abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by norm_num) (abs_sin_le_one _))
      (hg i).le
  have hheight := E.height hc r (by positivity) hdec
  exact ⟨fun _ => dyadic_moment hm hp hdec (by positivity) hheight,
    second_mean hm hp hg hs hj hu (eventually_ge_atTop 1 |>.mono ht) hk hsharp hdec
      (by positivity) hheight, signed_series hg hs,correction_nonconstant hg hs⟩

end PrimeBands
