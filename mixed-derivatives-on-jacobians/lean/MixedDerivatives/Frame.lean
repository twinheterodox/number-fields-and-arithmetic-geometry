module

public import MixedDerivatives.Trace

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset

variable {ι K : Type*} [Fintype ι] [Field K] {p N j a : ℕ} [CharP K p]

def iterDer (hp : p.Prime) (D : Derivation ℤ K K) : Derivation ℤ K K where
  toLinearMap := (D.toLinearMap : Module.End ℤ K)^p
  map_one_eq_zero' := by
    rw [pow_apply_eq_iterate]
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    rw [hn, Function.iterate_succ_apply]
    change (D : K → K)^[n] (D 1) = 0
    rw [Derivation.map_one_eq_zero]
    exact Function.iterate_fixed (map_zero D) n
  leibniz' x y := by
    simp only [pow_apply_eq_iterate, smul_eq_mul]
    exact (frobenius_rule hp D x y).trans (by rw [mul_comm _ y]; rfl)

theorem iterDer_apply (hp : p.Prime) (D : Derivation ℤ K K) (v : K) :
    iterDer hp D v = D^[p] v := by
  change ((D.toLinearMap : Module.End ℤ K)^p) v = _
  rw [pow_apply_eq_iterate]
  rfl

def dual (N a : ℕ) (x z : ι → K) (D : Derivation ℤ K K) : Prop :=
  ∀ r : ℕ, 1 ≤ r → 2*r < N → traceForm x z r (D ∘ x) = if r = a then 1 else 0

theorem restricted_trace (hp : p.Prime) (ho : Odd p) (D : Derivation ℤ K K)
    (x z : ι → K) (hz : ∀ t, z t^2 * (x t^N-1) = 1)
    (hn : N < p) (hn' : Odd N) (hj : 1 ≤ j) (hj' : 2*j < N)
    (hD : dual N a x z D) :
    traceForm x z j (iterDer hp D ∘ x) = ZMod.castHom (dvd_refl p) K (coeff p N j a) := by
  have h := trace_cartier hp ho D x z hz hn hn' hj (by omega) hD
  have he : iterDer hp D ∘ x = D^[p] ∘ x := by
    funext i; exact iterDer_apply hp D _
  rw [hD j hj hj'] at h
  have hk : D (if j = a then 1 else 0) = 0 := by split <;> simp
  obtain ⟨k,hk'⟩ := Nat.exists_eq_succ_of_ne_zero (show p-1 ≠ 0 by have := hp.two_le; omega)
  rw [hk',Function.iterate_succ_apply,hk,Function.iterate_fixed (map_zero D) k,sub_zero] at h
  rw [he,h]
end MixedDerivatives
