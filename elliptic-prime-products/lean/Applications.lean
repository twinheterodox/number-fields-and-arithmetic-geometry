module

public import Primitive
public import Geometry

@[expose] public section
noncomputable section
namespace PrimeBands
open Real MeasureTheory Set Filter

namespace Counts

variable {γ : ℕ → ℝ} {Z : Counts γ} {U : ℝ → ℝ}

theorem Series.mean (h : Z.Series U) (E : LocalData) {C : ℝ} (hc : 0 < C) (r : ℕ)
    {K : ℝ} (hk : 0 ≤ K) (hsharp : Sharp E.product U C r K) :
    MeanLaw (ratio E.product C r) γ :=
  mean_from_spectrum E hc r Z.pos Z.square_summable Z.cofinal h.1
    Z.tailConstant_nonneg Z.Hnonneg hk (fun _ => Z.size) h.2 hsharp

def D (Z : Counts γ) := returnConstant Z.tailConstant Z.L Z.W

theorem D_nonneg (Z : Counts γ) : 0 ≤ Z.D := by
  have := Z.tailConstant_nonneg
  have := Z.wpos
  have := Z.Lpos
  unfold D returnConstant
  positivity

theorem Series.returns (h : Z.Series U) {R : ℝ} (hr : 1 ≤ R) {q : ℕ}
    (hphase : ∀ i ∈ Z.J R, NearTurn (exp R) (γ i) q) :
    UnitBound (fun t => U (q+t) - U t) (Z.D * eps (exp R)^2) := by
  apply common_return _ _ Z.pos (exp_pos _) Z.wpos (one_le_exp (by linarith)) _ _ hphase h.1
  · rw [eps, log_exp, div_pow, sq_sqrt (exp_pos _).le, ← mul_div_assoc]
    exact h.2 R hr
  · rw [log_exp]; exact Z.coarse hr
  · rw [log_exp]; exact Z.rows hr

end Counts

/-- One grid for the disjoint union of the indexed spectra. Frequencies
that occur more than once are never silently collapsed. -/
theorem many_returns {n : ℕ} {γ : Fin n → ℕ → ℝ} (Z : ∀ i, Counts (γ i))
    {U : Fin n → ℝ → ℝ} (hu : ∀ i, (Z i).Series (U i)) {R : ℝ} (hr : 1 ≤ R)
    (d S N m : ℕ) (hd : 0 < d) (hs : 0 < S)
    (h : exp ((∑ i, (Z i).cost)*exp R*R) * ((m:ℝ)+S) ≤ N) :
    ∃ Q : Finset ℕ, m ≤ Q.card ∧
      (∀ q ∈ Q, d*S ≤ q ∧ q < d*N ∧
        ∀ i, UnitBound (fun t => U i (q+t) - U i t) ((∑ j, (Z j).D) * eps (exp R)^2)) ∧
      (∀ q ∈ Q, ∀ z ∈ Q, q < z → q+d ≤ z) := by
  classical
  let F := fun a : Σ i : Fin n, ↥((Z i).J R) => γ a.1 a.2.val
  have hb : (∏ a, ⌈exp R / F a⌉₊) * (m+S) ≤ N := by
    have hb' : (∏ a, (⌈exp R / F a⌉₊:ℝ)) ≤ exp ((∑ i, (Z i).cost)*exp R*R) := by
      rw [Fintype.prod_sigma, Finset.sum_mul, Finset.sum_mul, Real.exp_sum]
      refine Finset.prod_le_prod₀ (by intros; positivity) fun i _ => ?_
      exact (Finset.prod_attach ((Z i).J R) (fun j => (⌈exp R / γ i j⌉₊:ℝ))).le.trans
        ((Z i).record_bound hr)
    exact_mod_cast (mul_le_mul_of_nonneg_right hb' (by positivity : 0 ≤ (m:ℝ)+S)).trans h
  obtain ⟨Q,hm,hQ,hsep⟩ := phase_centers F (exp_pos _) (fun a => (Z a.1).pos a.2.val)
    d S N m hd hs hb
  refine ⟨Q,hm,fun q hq => ?_,hsep⟩
  obtain ⟨hlo,hhi,hph⟩ := hQ q hq
  refine ⟨hlo,hhi,fun i => ((hu i).returns hr (fun j hj => hph ⟨i,j,hj⟩)).mono ?_⟩
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun j => (Z j).D) (fun j _ => (Z j).D_nonneg)
      (Finset.mem_univ i)) (sq_nonneg _)

end PrimeBands
