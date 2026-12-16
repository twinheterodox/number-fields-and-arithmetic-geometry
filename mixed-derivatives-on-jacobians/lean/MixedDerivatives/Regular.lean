module

public import MixedDerivatives.Seven

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset

open Jet
variable {R K : Type} [CommRing R] [Field K] {p N l g : ℕ}
    {r : Reduction R K p} {x z : Fin g → R} {s : ℕ → ℕ} {F : Fields R}

variable {U : Subring R}

def invertibleAt (U : Subring R) (u : R) := ∃ w ∈ U, u*w=1

theorem cancel_mem {a b : R} (h : invertibleAt U a) (h' : a*b ∈ U) : b ∈ U := by
  obtain ⟨w,hw,hew⟩ := h
  rw [← one_mul b,← hew,mul_right_comm]
  exact U.mul_mem h' hw

theorem trace_mem (x v : Fin g → R) (hx : ∀ t, x t ∈ U)
    (h : ∀ j < g, ∑ t, v t * x t^j ∈ U)
    (S : Finset (Fin g)) (k : ℕ) (hk : k+S.card < g) :
    ∑ t, v t * x t^k * ∏ j ∈ S, (x t-x j) ∈ U := by
  induction S using Finset.induction_on generalizing k with
  | empty => simpa using (h k (by simpa using hk))
  | @insert i S hmem ih =>
    rw [card_insert_of_notMem hmem] at hk
    have he (t : Fin g) : v t*x t^k * ∏ u ∈ insert i S, (x t - x u) =
        v t*x t^(k+1) * (∏ u ∈ S,(x t - x u)) -
        x i * (v t*x t^k * (∏ u ∈ S,(x t - x u))) := by
      rw [prod_insert hmem,pow_succ]
      ring
    rw [sum_congr rfl (fun t _ => he t),sum_sub_distrib,← mul_sum]
    exact U.sub_mem (ih _ (by omega : k+1+S.card < g)) (U.mul_mem (hx i) (ih k (by omega)))

theorem dual_mem {a : ℕ} (D : Derivation ℤ R R) (hs : N = 2*g+1)
    (hd : dualAt N a x z D) (hx : ∀ t, x t ∈ U)
    (hu : ∀ t u, t ≠ u → invertibleAt U (x t-x u)) (t : Fin g) :
    z t * D (x t) ∈ U := by
  classical
  let v := fun i => z i * D (x i)
  have h (j : ℕ) (hj : j < g) : ∑ i, v i * x i^j ∈ U := by
    have he : ∑ i, v i*x i^j = traceForm x z (j+1) (D ∘ x) := by
      unfold traceForm
      apply sum_congr rfl
      intro i _
      simp only [Function.comp_apply,Nat.add_sub_cancel,v]
      ring
    rw [he,hd _ (by omega) (by omega)]
    split
    · exact U.one_mem
    · exact U.zero_mem
  let S := univ.erase t
  have hs' : S.card < g := by
    simpa only [card_univ,Fintype.card_fin] using card_erase_lt_of_mem (mem_univ t)
  have hm := trace_mem x v hx h S 0 (by omega)
  rw [sum_eq_single_of_mem t (mem_univ _),pow_zero,mul_one] at hm
  · have ht (s : Finset (Fin g)) (hn : t ∉ s) (hh : v t * ∏ i ∈ s,(x t-x i) ∈ U) :
        v t ∈ U := by
      induction s using Finset.induction_on with
      | empty => simpa using hh
      | @insert j s hj ih =>
        rw [prod_insert hj,mul_left_comm] at hh
        simp only [mem_insert,not_or] at hn
        exact ih hn.2 (cancel_mem (hu t j hn.1) hh)
    exact ht S (notMem_erase _ _) hm
  · intro i _ hi
    rw [prod_eq_zero (show i ∈ S from mem_erase.mpr ⟨hi,mem_univ _⟩) (sub_self _),mul_zero]

theorem ordinate_rule [IsDomain R] (D : Derivation ℤ R R) {u y v : R}
    (hc : y^2=u^N-1) (hz : v*y=1) :
    2 * D y = (N:R) * u^(N-1) * (v * D u) := by
  have h := congrArg D hc
  rw [sq,Derivation.leibniz,smul_eq_mul,map_sub,D.map_one_eq_zero,sub_zero,
    Derivation.leibniz_pow,nsmul_eq_mul,smul_eq_mul] at h
  apply mul_left_cancel₀ (right_ne_zero_of_mul_eq_one hz)
  linear_combination h - (N:R)*u^(N-1)*D u*hz
end MixedDerivatives
