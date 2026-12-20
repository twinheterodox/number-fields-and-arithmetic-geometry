module
public import Budgets
@[expose] public section
noncomputable section
namespace PrimeBands
open Real Filter Set

theorem grid {η : ℝ} (he : 0 < η) (he' : η ≤ 1/4) :
    ∀ᶠ Q : ℝ in atTop, ∀ L T : ℝ, 6 ≤ L → L ≤ Q → 1 ≤ log T → log T ≤ L →
      ∀ K : ℝ, K*T*log T ≤ η/2 * Q →
      ∃ d S N m : ℕ, 0 < d ∧ 0 < S ∧ exp (K*T*log T)*((m:ℝ)+S) ≤ N ∧
        2*log T ≤ d ∧ 2*exp (Q/2) ≤ (d:ℝ)*S ∧ (d:ℝ)*N + log T < exp Q ∧
        4*exp ((1-η)*Q) ≤ m := by
  filter_upwards [grows 60 1 (show 0 < η/2 by positivity)] with Q h L T hl hlq _ ht K hk
  rw [pow_one] at h
  have hq : 0 < Q := by linarith
  have h1 : 1 ≤ exp ((1-η)*Q) := one_le_exp_iff.mpr (by nlinarith)
  have h2 : exp (Q/2) ≤ exp ((1-η)*Q) := exp_le_exp.mpr (by nlinarith)
  have h3 : 1 ≤ exp ((1-η/2)*Q) := one_le_exp_iff.mpr (by nlinarith)
  let d := ⌈2*L⌉₊
  let S := ⌈2*exp (Q/2)⌉₊
  let m := ⌈4*exp ((1-η)*Q)⌉₊
  let N := ⌈8*exp ((1-η/2)*Q)⌉₊
  have hd : 2*L ≤ d := Nat.le_ceil _
  have hs : 2*exp (Q/2) ≤ S := Nat.le_ceil _
  have hp : 1 ≤ (d:ℝ) := by linarith
  refine ⟨d,S,N,m,by exact_mod_cast (by linarith : (0:ℝ) < d),
    by exact_mod_cast (by linarith [exp_pos (Q/2)] : (0:ℝ) < S),?_,by linarith,
    hs.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hp),?_,Nat.le_ceil _⟩
  · have hm : (m:ℝ)+S ≤ 8*exp ((1-η)*Q) := by
      unfold m S
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*exp ((1-η)*Q)),
        Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*exp (Q/2))]
    calc
      _ ≤ exp (η/2*Q)*(8*exp ((1-η)*Q)) := by gcongr
      _ = 8*exp ((1-η/2)*Q) := by rw [mul_left_comm,← exp_add]; ring_nf
      _ ≤ _ := Nat.le_ceil _
  · have hd' : (d:ℝ) ≤ 3*Q := by
      unfold d
      linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 2*L)]
    have hn : (N:ℝ) ≤ 9*exp ((1-η/2)*Q) := by
      unfold N
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*exp ((1-η/2)*Q))]
    have hh : 60*Q*exp ((1-η/2)*Q) ≤ exp Q := by
      refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans_eq ?_
      rw [← exp_add]; ring_nf
    have hm := mul_le_mul hd' hn (Nat.cast_nonneg _) (by positivity)
    nlinarith

theorem centers {n : ℕ} {γ : Fin n → ℕ → ℝ} (Z : ∀ i, Counts (γ i))
    {U : Fin n → ℝ → ℝ} (hu : ∀ i, (Z i).Series (U i)) {η C : ℝ}
    (he : 0 < η) (he' : η ≤ 1/4) (hc : 1 ≤ C) (hk : (∑ i, (Z i).cost) ≤ η/2*C) :
    ∀ᶠ L : ℝ in atTop, ∃ Q : Finset ℕ, 4*exp ((1-η)*exp L) ≤ Q.card ∧
      Separated Q (log (height C L)) ∧
      ∀ q ∈ Q, 2*height C L ≤ q ∧ 2*exp (exp L/2) ≤ q ∧
        (q:ℝ)+log (height C L) < exp (exp L) ∧
        ∀ i, UnitBound (fun t => U i (q+t) - U i t) ((∑ j, (Z j).D)*eps (height C L)^2) := by
  filter_upwards [heights hc,tendsto_exp_atTop.eventually (grid he he'),
    tendsto_exp_atTop.eventually (grows 1 1 (show (0:ℝ)<1/2 by norm_num))]
    with L h hg hw
  obtain ⟨hl,ht,hb,hn,hl',_⟩ := h
  have ht' : 1 ≤ log (height C L) := by linarith
  have hp : 0 < L := by linarith
  have hc' : 0 < C := by linarith
  have hcost : (∑ i, (Z i).cost)*height C L*log (height C L) ≤ η/2*exp L := by
    calc
      _ ≤ η/2*C*height C L*L := by gcongr
      _ = _ := by unfold height; field_simp
  obtain ⟨d,S,N,m,hd,hs,hbudget,hgap,hmin,hmax,hm⟩ :=
    hg L _ hl (by linarith [add_one_le_exp L]) ht' hl' _ hcost
  have heq := exp_log ht
  obtain ⟨Q,hcard,hq,hsep⟩ := many_returns Z hu ht' d S N m hd hs (by rw [heq]; exact hbudget)
  rw [heq] at hq
  refine ⟨Q,hm.trans (by exact_mod_cast hcard),?_,?_⟩
  · intro q hq' z hz hz'
    have h' : (q:ℝ)+d ≤ z := by exact_mod_cast hsep q hq' z hz hz'
    linarith
  intro q hq'
  obtain ⟨ha,hb',hr⟩ := hq q hq'
  have hlow := hmin.trans (show (d:ℝ)*S ≤ q by exact_mod_cast ha)
  have hhigh : (q:ℝ) < d*(N:ℝ) := by exact_mod_cast hb'
  rw [one_mul,pow_one,one_div,inv_mul_eq_div] at hw
  exact ⟨by linarith,hlow,by linarith,hr⟩

end PrimeBands
