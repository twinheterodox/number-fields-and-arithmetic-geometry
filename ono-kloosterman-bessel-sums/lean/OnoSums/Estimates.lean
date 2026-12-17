module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace OnoSums
open Finset Real

def majorant (j : ℕ) : ℝ := 1 / ((j:ℝ)+2)^3

-- proofs
/-- Both Fourier normalizations, including the diagonal correction. -/
theorem separation (P : IntermediateField ℚ ℂ) (b a delta S : ℂ)
    (hb : b ∈ P) (hn : b ≠ 0) (ha : a ∈ P) (hd : delta ∈ P)
    (hp : Transcendental P (π:ℂ)) (eq : a = delta + π*b*S) (hs : S ≠ 0) :
    Transcendental P S := by
  intro alg
  let L := algebraicClosure P ℂ
  have mem (z : ℂ) (hz : z ∈ P) : z ∈ L := L.algebraMap_mem ⟨z,hz⟩
  have sm : S ∈ L := mem_algebraicClosure_iff.mpr alg
  have pm := L.div_mem (L.sub_mem (mem a ha) (mem delta hd)) (L.mul_mem (mem b hb) sm)
  rw [eq,add_sub_cancel_left,mul_assoc,mul_div_cancel_right₀ _ (mul_ne_zero hn hs)] at pm
  exact hp (mem_algebraicClosure_iff.mp pm)

theorem cubic_partial (n : ℕ) :
    (∑ j ∈ range (n+1), majorant j) + 1/(2*((n:ℝ)+2)^2) ≤ 1/4 := by
  induction n with
  | zero => norm_num [majorant]
  | succ n ih =>
    rw [sum_range_succ]
    have step : majorant (n+1) + 1/(2*((↑(n+1:ℕ):ℝ)+2)^2) ≤
        1/(2*((n:ℝ)+2)^2) := by
      unfold majorant
      push_cast
      field_simp
      nlinarith
    linarith

theorem cubic_tail : Summable majorant ∧ (∑' j, majorant j) ≤ 1/4 := by
  have nn (j) : 0 ≤ majorant j := by unfold majorant; positivity
  have ub (n) : (∑ j ∈ range n, majorant j) ≤ 1/4 := by
    cases n with
    | zero => norm_num
    | succ n => exact le_trans (le_add_of_nonneg_right (by positivity)) (cubic_partial n)
  exact ⟨summable_of_sum_range_le nn ub,Real.tsum_le_of_sum_range_le nn ub⟩

/-- A power series supported on degrees at least three, specified by its
summable nonnegative term values at the leading argument. -/
theorem tail_bound (a : ℕ → ℝ) (s : ℕ → ℕ) (u : ℕ → ℝ)
    (ha : ∀ m, 0 ≤ a m) (hs : ∀ m, 3 ≤ s m) (hu : ∀ j, |u j| ≤ 1)
    (h : Summable a) :
    let T := fun j : ℕ => |u j| * ∑' m, a m / ((j:ℝ)+2)^(s m)
    Summable T ∧ (∑' j, T j) ≤ (∑' m, a m)/4 := by
  intro T
  have nn : 0 ≤ ∑' m, a m := tsum_nonneg ha
  have low (j m : ℕ) : 0 ≤ a m / ((j:ℝ)+2)^(s m) :=
    div_nonneg (ha m) (by positivity)
  have tn (j) : 0 ≤ T j := mul_nonneg (abs_nonneg _) (tsum_nonneg (low j))
  have bd (j) : T j ≤ majorant j * ∑' m, a m := by
    have ht (m) : a m / ((j:ℝ)+2)^(s m) ≤ majorant j * a m := by
      rw [majorant,one_div,inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (ha m) (by positivity)
        (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) j]) (hs m))
    apply le_trans (mul_le_of_le_one_left (tsum_nonneg (low j)) (hu j))
    rw [← h.tsum_mul_left]
    exact (Summable.of_nonneg_of_le (low j) ht (h.mul_left _)).tsum_le_tsum ht (h.mul_left _)
  have hT := Summable.of_nonneg_of_le tn bd (cubic_tail.1.mul_right _)
  refine ⟨hT,(hT.tsum_le_tsum bd (cubic_tail.1.mul_right _)).trans ?_⟩
  rw [cubic_tail.1.tsum_mul_right]
  nlinarith [mul_le_mul_of_nonneg_right cubic_tail.2 nn]

theorem seventh_term {x g : ℝ} (hg : 1 ≤ g) (hx : 6*g < x/2) :
    4*(81*(x/2)*√g) < (x/2)^7 / (6*24) := by
  have h0 : 0 < x/2 := by linarith
  have h1 : √g ≤ g := by nlinarith [Real.sq_sqrt (show 0 ≤ g by linarith)]
  have h2 : g ≤ g^6 := le_self_pow₀ hg (by decide)
  have h3 := pow_lt_pow_left₀ hx (by linarith) (by decide : 6 ≠ 0)
  nlinarith [mul_lt_mul_of_pos_right h3 h0, mul_le_mul_of_nonneg_right (h1.trans h2) h0.le]

theorem weight_two {x g leading linear rest : ℝ} (hg : 1 ≤ g) (hx : 6*g < x/2)
    (hlead : (x/2)^7 / (6*24) ≤ leading)
    (hl : |linear| ≤ 81*(x/2)*√g) (hr : |rest| ≤ leading/4) :
    0 < leading + linear + rest := by
  linarith [seventh_term hg hx,neg_le_abs linear,neg_le_abs rest,abs_nonneg rest]

end OnoSums
