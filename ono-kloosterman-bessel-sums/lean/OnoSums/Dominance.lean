module

public import OnoSums.Weights
public import OnoSums.Bessel
public import OnoSums.Estimates

@[expose] public section
noncomputable section
namespace OnoSums

open Real
variable {N a b ν : ℕ} {x : ℝ}

def linearCost (ν g : ℕ) (x : ℝ) := if ν = 1 then x * √(g:ℝ) else 0

def budget (ν g : ℕ) (x : ℝ) (i : ℕ) :=
  linearCost ν g x * divisorTerm (i+2) + bessel .modified ν x * majorant i

def tail (N a b ν : ℕ) (x : ℝ) (i : ℕ) :=
  unitWeight N a b (i+2) * bessel .modified ν (x/((i:ℝ)+2))

theorem tail_bound_actual (hx : 0 < x) (hN : 0 < N) (ha : 0 < a) (hb : 0 < b)
    (hν : ν = 1 ∨ 3 ≤ ν) (hw : ν = 1 → Weil) (i : ℕ) :
    |tail N a b ν x i| ≤ budget ν (Nat.gcd a b) x i := by
  have hy : 1 ≤ (i:ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) i]
  have hu := unit_le a b hN (show 0 < i+2 by omega)
  rw [tail,budget,abs_mul,abs_of_nonneg (mod_nn ν (show 0 ≤ x/((i:ℝ)+2) by positivity))]
  have eq : bessel .modified ν x * majorant i = bessel .modified ν x / ((i:ℝ)+2)^3 := by
    rw [majorant,one_div,← div_eq_mul_inv]
  rw [eq]
  rcases hν with rfl | h
  · rw [linearCost,ite_eq_left rfl]
    have hlin := linear_weight (hw rfl) hN ha hb (show 0 < i+2 by omega)
    push_cast at hlin
    apply (mul_le_mul_of_nonneg_left (linear_bessel hx.le hy) (abs_nonneg _)).trans
    rw [mul_add]
    apply add_le_add
    · rw [mul_div_assoc',mul_comm _ x,mul_div_assoc,mul_assoc x]
      exact mul_le_mul_of_nonneg_left hlin hx.le
    exact mul_le_of_le_one_left (div_nonneg (mod_nn 1 hx.le) (by positivity)) hu
  rw [linearCost,ite_eq_right (by omega),zero_mul,zero_add]
  exact (mul_le_of_le_one_left (mod_nn ν (by positivity)) hu).trans (high_bessel hx.le hy h)

theorem div_tail : Summable (fun i => divisorTerm (i+2)) ∧
    (∑' i, divisorTerm (i+2)) ≤ 81 := by
  have hs := (summable_nat_add_iff 2).mpr divisor_sum.1
  exact ⟨hs, (hs.tsum_le_tsum_of_inj (fun i => i+2) (fun _ _ h => Nat.add_right_cancel h)
    (fun i _ => divisor_nn i) (fun _ => le_rfl) divisor_sum.1).trans divisor_sum.2⟩

theorem budget_bound (hx : 0 < x) (g : ℕ) (hg : 1 ≤ (g:ℝ)) (hxg : 6*g < x) (ν : ℕ) :
    Summable (budget ν g x) ∧ (∑' i, budget ν g x i) < bessel .modified ν x := by
  have ha := div_tail.1.mul_left (linearCost ν g x)
  have hb := cubic_tail.1.mul_left (bessel .modified ν x)
  refine ⟨ha.add hb,?_⟩
  unfold budget
  rw [ha.tsum_add hb,div_tail.1.tsum_mul_left,cubic_tail.1.tsum_mul_left]
  have hp := mod_pos ν hx
  have h1 := mul_le_mul_of_nonneg_left cubic_tail.2 hp.le
  have h2 : linearCost ν g x * (∑' i, divisorTerm (i+2)) < bessel .modified ν x/4 := by
    unfold linearCost
    split
    · rename_i h
      subst ν
      have se := seventh_term (x:=2*x) hg (by linarith)
      rw [show 2*x/2 = x by ring] at se
      have := mul_le_mul_of_nonneg_left div_tail.2 (show 0 ≤ x*√(g:ℝ) by positivity)
      nlinarith [mod_seventh hx.le]
    rw [zero_mul]
    positivity
  linarith

theorem argument_bound (ha : 0 < a) (hb : 0 < b) :
    1 ≤ (Nat.gcd a b:ℝ) ∧ 6 * (Nat.gcd a b:ℝ) < halfArg a b := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  have hm : (Nat.gcd a b:ℝ) ≤ √((a:ℝ)*b) := by
    have l : (Nat.gcd a b : ℝ) ≤ a := by exact_mod_cast Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)
    have r : (Nat.gcd a b : ℝ) ≤ b := by exact_mod_cast Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)
    rw [← Real.sqrt_sq (show 0 ≤ (Nat.gcd a b : ℝ) by positivity)]
    apply Real.sqrt_le_sqrt
    rw [sq]
    gcongr
  refine ⟨by exact_mod_cast hg,?_⟩
  exact mul_lt_mul_of_lt_of_le_of_pos_of_nonneg
    (show 6 < 2*π by linarith [Real.pi_gt_three]) hm (by positivity) (by positivity)

end OnoSums
