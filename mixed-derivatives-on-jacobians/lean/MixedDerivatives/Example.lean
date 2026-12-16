module

public import MixedDerivatives.TwoFields

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset

open Jet
variable {R K : Type} [CommRing R] [Field K] {p N l g : ℕ}
    {r : Reduction R K p} {x z : Fin g → R} {s : ℕ → ℕ} {F : Fields R}

variable {O : Type} [CommRing O] {y : Fin g → R}

variable {L : Type} [Field L] [CharP L 11] [CharP K 11] [IsDomain R] [CharZero R]
    [IsDomain O] [CharZero O]

theorem Germ.eleven_product (t : Germ 11 7 x y O)
    (r : Reduction R K 11) (q : Reduction O L 11) (hs : 7 = 2*g+1)
    (hu : ∀ n : ℕ, ¬11 ∣ n → IsUnit (n:R))
    (hz : ∀ i, z i*y i = 1) (hfinite : (t.B.map r.map : Set K).Finite)
    (P Q : Derivation ℤ R R) (hP : dualAt 7 2 x z P) (hQ : dualAt 7 1 x z Q)
    (hp₀ : ∀ u ∈ t.B, P u = 0) (hq₀ : ∀ u ∈ t.B, Q u = 0) (k u : ℕ) :
    let A := t.specialize (P^[11+k*1330] (Q^[9+u*1330] (∏ j, x j)))
    Exact 11 (k*11+u*121) A ∧
      ∃ w : O, A = (11:O)^(k*11+u*121)*w ∧ q.map w = 5*4^(k+u) := by
  have : Field.FG K := t.fg r (by decide) hfinite
  have hb := t.roots r (by decide) hfinite
  obtain ⟨F,T,_,hP',hQ',hT,hv⟩ := t.seven_fields (by decide) (by decide)
    (Or.inr ⟨by decide,rfl,rfl⟩) r hs hu hz hfinite hP hQ hp₀ hq₀
  have hh := (t.divisor r (by decide) hs hu hz hb).eleven_law (F:=F)
    (by rw [hP'];exact hP) (by rw [hQ'];exact hQ) T q
    (fun i => by rw [hT];exact t.abscissas i) k u
  simpa only [mixedAt,hP',hQ',hv] using hh

omit [IsDomain R] [CharZero R] in
theorem independent_directions (l N : ℕ) (d : ℕ → ℕ)
    (D : ℕ → Derivation ℤ R R) (hd : ∀ i ≤ l, dualAt N (d i) x z (D i))
    (hi : ∀ i ≤ l, 1 ≤ d i ∧ 2*d i < N)
    (hinj : Set.InjOn d (Set.Iic l)) (u : ℕ → R)
    (he : ∑ i ∈ range (l+1), u i • D i = 0) : ∀ i ≤ l, u i = 0 := by
  intro j hj
  have hr : (∑ i ∈ range (l+1), u i * traceForm x z (d j) (D i ∘ x)) = 0 := by
    simp only [traceForm,Function.comp_apply,mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro t _
    have hh : ∑ i ∈ range (l+1), u i * (D i) (x t) = 0 := by
      have hl : ((∑ i ∈ range (l+1), u i • D i : Derivation ℤ R R) : R →ₗ[ℤ] R) (x t) = 0 := by
        rw [he];rfl
      rw [Derivation.coe_sum_linearMap,LinearMap.sum_apply] at hl
      exact hl
    simp_rw [mul_left_comm (u _) (z t*x t^(d j-1))]
    rw [← mul_sum,hh,mul_zero]
  rw [sum_eq_single_of_mem j (mem_range.mpr (show j < l+1 by omega)),hd j hj _ (hi j hj).1 (hi j hj).2,
    ite_eq_left rfl,mul_one] at hr
  · exact hr
  · intro i hi' hij
    have hh := Nat.le_of_lt_succ (mem_range.mp hi')
    rw [hd i hh _ (hi j hj).1 (hi j hj).2,
      ite_eq_right (fun h => hij (hinj hh hj h.symm)),mul_zero]
end MixedDerivatives
