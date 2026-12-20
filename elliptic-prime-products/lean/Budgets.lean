module
public import Growth
@[expose] public section
noncomputable section
namespace PrimeBands
open Real Filter Set

private theorem logarithm_cases {K η : ℝ} (_hk : 0 ≤ K) (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ m : ℝ, 2 ≤ m → 36*K*m^3*L ≤ η*exp L →
      K*m^3*L^3 ≤ η*exp L*(log m)^2 := by
  filter_upwards [eventually_ge_atTop 6,grows (4*K/η) 3 (show (0:ℝ)<1/2 by norm_num)]
    with L hl h m hm hsmall
  have hp : 0 < m := by linarith
  have hn : 0 < L := by linarith
  rcases le_total (L/6) (log m) with hh|hh
  · calc
      _ = 36*K*m^3*L*(L/6)^2 := by ring
      _ ≤ _ := mul_le_mul hsmall (pow_le_pow_left₀ (by positivity) hh 2)
        (by positivity) (by positivity)
  have hpow : m^3 ≤ exp (1/2*L) := by
    rw [← log_le_log_iff (by positivity) (exp_pos _),log_pow,log_exp]
    push_cast; linarith
  rw [div_mul_eq_mul_div,div_le_iff₀ hη] at h
  calc
    _ = 4*K*L^3*m^3*(1/2)^2 := by ring
    _ ≤ exp (1/2*L)*η*exp (1/2*L)*(log m)^2 :=
      mul_le_mul (mul_le_mul h hpow (by positivity) (by positivity))
        (pow_le_pow_left₀ (by norm_num) (log_half hm) 2) (by positivity) (by positivity)
    _ = _ := by rw [mul_right_comm (exp _) η,← exp_add,show 1/2*L+1/2*L=L by ring,mul_comm (exp L) η]

theorem budgets {η C b : ℝ} (hη : 0 < η) (hc : 1 ≤ C) (hb : 0 ≤ b) (n : ℕ) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ L : ℝ in atTop, ∀ M : ℕ, 32 ≤ M → (M:ℝ)^3*L ≤ a * exp L →
      log M + radius M ≤ log (height C L) ∧
      2*n*(b*L^3/exp L) ≤ offset L * η * (1:ℝ)^2 ∧
      2*n*(96*((M:ℝ)/log M)^2*(b*L^3/exp L)) ≤ radius M / 2 * η * (1/16:ℝ)^2 ∧
      2*(1/16:ℝ)+6/M < 1/2 := by
  let K := 393216 * (n:ℝ) * b
  have hk : 0 ≤ K := by unfold K; positivity
  let a := min 1 (η/(36*K+1))
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a,ha,?_⟩
  filter_upwards [heights hc,eventually_ge_atTop (2*n*b/η),
    logarithm_cases hk hη] with L h hl hcases M hm hsmall
  have hm' : (32:ℝ) ≤ M := by exact_mod_cast hm
  have hp : (0:ℝ) < M := by linarith
  have hg : 0 < log M := log_pos (by linarith)
  have hn : 6 ≤ L := h.1
  have hn' : 0 < L := by linarith
  refine ⟨?_,?_,?_,?_⟩
  · have hpw : (M:ℝ)^3 ≤ exp L :=
      (le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ L)).trans
        (hsmall.trans (mul_le_of_le_one_left (exp_pos _).le (min_le_left _ _)))
    have ht := log_le_log (by positivity) hpw
    rw [log_pow,log_exp] at ht
    push_cast at ht
    linarith [h.2.2.2.1,(rad (show 2 ≤ M by omega)).2.1]
  · have hl' : 2*n*b ≤ L^3*η :=
      (div_le_iff₀ hη).mp (hl.trans (le_self_pow₀ (by linarith) (by decide : (3:ℕ) ≠ 0)))
    rw [offset]
    field_simp
    nlinarith
  · have ha' : 36*K*a ≤ η := by
      have h' := (le_div_iff₀ (by positivity : 0 < 36*K+1)).mp
        (show a ≤ η/(36*K+1) from min_le_right _ _)
      linarith
    have hh := hcases M (by linarith) (calc
      _ = 36*K*((M:ℝ)^3*L) := by ring
      _ ≤ 36*K*(a*exp L) := mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; gcongr)
    unfold K at hh
    unfold radius
    field_simp
    linarith
  · have hh : (6:ℝ)/M ≤ 6/32 := by gcongr
    linarith

theorem height_budget {C L B : ℝ} (hc : 1 ≤ C) (hl : 6 ≤ L) (hb : 0 ≤ B)
    (ht : 1 ≤ log (height C L)) (hu : log (height C L) ≤ L) :
    B * eps (height C L)^2 ≤ B*C*L^3/exp L := by
  have hc' : 0 < C := by linarith
  have hl' : 0 < L := by linarith
  have ht' : 0 < height C L := by unfold height; positivity
  rw [eps,div_pow,sq_sqrt ht'.le]
  calc
    _ ≤ B * (L^2 / height C L) := by gcongr
    _ = _ := by unfold height; field_simp
end PrimeBands
