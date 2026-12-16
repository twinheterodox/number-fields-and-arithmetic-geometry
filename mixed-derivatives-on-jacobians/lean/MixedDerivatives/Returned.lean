module

public import MixedDerivatives.Path

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset

namespace Jet
open PowerSeries
variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {p : ℕ} {D : Derivation ℤ R R}
local notation "cf" => PowerSeries.coeff

variable {K : Type*} [Field K] [CharP K p] {N a b j g : ℕ} {x z : Fin g → R}

omit [CharP K p] in
theorem Smooth.initial (s : Smooth p D) (r : Reduction R K p) (hd : dualAt N a x z D) :
    testDual N a (diff R p) (eval r s.prime) (s.arc ∘ x) (s.arc ∘ z) := by
  intro i hi hi'
  have h := congrArg r.map (hd i hi hi')
  simp only [traceForm,Function.comp_apply,map_sum,map_mul,map_pow,apply_ite r.map,map_one,map_zero] at h
  simp only [Function.comp_apply,s.arc_apply,diff_cut,eval_cut,s.const,
    ← coeff_zero_eq_constantCoeff_apply,coeff_derivative,
    Nat.cast_zero,zero_add,mul_one,s.first]
  exact h

theorem Smooth.returned [Field.FG K] (s : Smooth p D) (r : Reduction R K p)
    (hc : ∀ t, z t^2*(x t^N-1) = 1) (hd : dualAt N a x z D)
    (c : Chart N (r.map ∘ x) (r.map ∘ z)) (E : Derivation ℤ K K)
    (hE : dual N j (r.map ∘ x) (r.map ∘ z) E)
    (hn : N < p) (hj : 0 < j) (hj' : 2*j < N)
    (hb : N < 2*b) (hb' : b < N) (he : j ≡ p*b [MOD N])
    (ha : 1 ≤ a) (ha' : 2*a < N) (hae : b ≡ p*a [MOD N]) :
    s.action r = (ZMod.castHom (dvd_refl p) K (returnUnit p N j a)) • E := by
  obtain ⟨f⟩ := s.path r hc hd
  apply c.separates
  intro i hi hi'
  have hh := (actual r s.prime).all_weights s.prime s.odd ⟨g,c.size⟩ hn
    (s.initial r hd) (curve_map s.arc hc) f hj hj' hb hb' he ha ha' hae i hi hi'
  have hzero : D (traceForm x z i (D ∘ x)) = 0 := by
    rw [hd i hi hi']
    split
    · exact D.map_one_eq_zero
    · exact map_zero D
  rw [s.trace r x z i hzero] at hh
  have hs (u : K) : traceForm (r.map ∘ x) (r.map ∘ z) i
      ((u • E : Derivation ℤ K K) ∘ (r.map ∘ x)) =
      u * traceForm (r.map ∘ x) (r.map ∘ z) i (E ∘ (r.map ∘ x)) := by
    unfold traceForm
    rw [mul_sum]
    apply sum_congr rfl
    intro t _
    simp only [Function.comp_apply,smul_apply,smul_eq_mul]
    ring
  rw [hs,hE i hi hi']
  apply transfer_inj r s.prime
  apply neg_injective
  rw [hh]
  split <;> simp
end Jet
end MixedDerivatives
