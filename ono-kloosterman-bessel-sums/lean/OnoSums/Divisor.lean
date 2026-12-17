module

public import OnoSums.Zeta

@[expose] public section
noncomputable section
namespace OnoSums

open Finset Real

theorem z_mul (d e : ℕ) : z (d*e) = z d * z e := by
  simp only [z,Nat.cast_mul,sqrt_mul (Nat.cast_nonneg d),one_div,mul_inv]
  ring

abbrev Quad := (ℕ × ℕ) × (ℕ × ℕ)
def qval (x : Quad) : ℝ := (z x.1.1 * z x.1.2) * (z x.2.1 * z x.2.2)
def back (x : Quad) : Σ _ : ℕ, ℕ × ℕ :=
  ⟨(x.1.1*x.1.2)*(x.2.1*x.2.2),x.1.1*x.1.2,x.1.1*x.2.1⟩
def code (t : Σ _ : ℕ, ℕ × ℕ) : Quad :=
  let d := t.2.1
  let e := t.2.2
  let g := d.gcd e
  ((g,d/g),(e/g,t.1 / d.lcm e))

def pairs (k : ℕ) := (range k).sigma fun n => n.divisors ×ˢ n.divisors

theorem back_code {k : ℕ} (t : Σ _ : ℕ, ℕ × ℕ) (ht : t ∈ pairs k) : back (code t) = t := by
  rcases t with ⟨n,d,e⟩
  simp only [pairs,mem_sigma,mem_product,Nat.mem_divisors] at ht
  obtain ⟨_,⟨hd,hn⟩,he,_⟩ := ht
  have hg : 0 < d.gcd e := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn))
  have eq : d * (e / d.gcd e) = d.lcm e := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [Nat.gcd_mul_lcm,mul_left_comm,Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)]
  simp only [code,back,Nat.mul_div_cancel' (Nat.gcd_dvd_left d e),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right d e),← mul_assoc,eq,
    Nat.mul_div_cancel' (Nat.lcm_dvd hd he)]

theorem qval_sum : Summable qval ∧ (∑' q, qval q) ≤ 81 := by
  let h : ℕ × ℕ → ℝ := fun a => z a.1 * z a.2
  have hs := z_sum.1
  have hh : Summable h := summable_mul_of_summable_norm hs.norm hs.norm
  refine ⟨summable_mul_of_summable_norm hh.norm hh.norm,?_⟩
  have e : (∑' x, h x) = (∑' x, z x)^2 := by
    rw [sq,tsum_mul_tsum_of_summable_norm hs.norm hs.norm]
  have f : (∑' x, qval x) = (∑' x, h x)^2 := by
    rw [sq,tsum_mul_tsum_of_summable_norm hh.norm hh.norm]
    rfl
  rw [f,e,← pow_mul]
  exact (pow_le_pow_left₀ (tsum_nonneg z_nn) z_sum.2 4).trans (by norm_num)

def divisorTerm (n : ℕ) : ℝ := (n.divisors.card : ℝ)^2 * z n

theorem divisor_nn (n : ℕ) : 0 ≤ divisorTerm n := mul_nonneg (sq_nonneg _) (z_nn _)

theorem divisor_partial (k : ℕ) : (∑ n ∈ range k, divisorTerm n) ≤ 81 := by
  have hi : Set.InjOn code (pairs k) := by
    intro x hx y hy h
    rw [← back_code x hx,← back_code y hy,h]
  calc
    _ = ∑ t ∈ pairs k, z t.1 := by
      rw [pairs,Finset.sum_sigma]
      simp [divisorTerm,sq,mul_assoc]
    _ = ∑ q ∈ (pairs k).image code, qval q := by
      rw [Finset.sum_image hi]
      apply sum_congr rfl
      intro t ht
      have h := congrArg Sigma.fst (back_code t ht)
      rw [← h]
      simp only [back,z_mul,qval]
    _ ≤ ∑' q, qval q := qval_sum.1.sum_le_tsum _ (fun q _ =>
      mul_nonneg (mul_nonneg (z_nn _) (z_nn _)) (mul_nonneg (z_nn _) (z_nn _)))
    _ ≤ _ := qval_sum.2

theorem divisor_sum : Summable divisorTerm ∧ (∑' n, divisorTerm n) ≤ 81 :=
  ⟨summable_of_sum_range_le divisor_nn divisor_partial,
   Real.tsum_le_of_sum_range_le divisor_nn divisor_partial⟩

end OnoSums
