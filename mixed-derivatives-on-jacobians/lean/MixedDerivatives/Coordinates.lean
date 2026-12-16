module

public import MixedDerivatives.Frame
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset


variable {g p N a b : ℕ} {K : Type*} [Field K]

structure Chart (N : ℕ) (x z : Fin g → K) : Prop where
  size : N = 2*g+1
  points : Function.Injective x
  curve : ∀ t, z t^2 * (x t^N-1) = 1
  coordinates : ∀ E : Derivation ℤ K K, (∀ t, E (x t) = 0) → E = 0

variable {x z : Fin g → K}

theorem Chart.separates (c : Chart N x z) (E F : Derivation ℤ K K)
    (h : ∀ i : ℕ, 1 ≤ i → 2*i < N → traceForm x z i (E ∘ x) = traceForm x z i (F ∘ x)) :
    E = F := by
  let v := fun t => z t * ((E-F) (x t))
  have hv : v = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero c.points
    intro i
    have hi := sub_eq_zero.mpr (h (i.val+1) (by omega) (by have := c.size; omega))
    unfold traceForm at hi
    rw [← sum_sub_distrib] at hi
    refine Eq.trans (sum_congr rfl fun t _ => ?_) hi
    simp only [v, sub_apply, Function.comp_apply, Nat.add_sub_cancel]
    ring
  apply sub_eq_zero.mp
  apply c.coordinates
  intro t
  have hz : z t ≠ 0 := by
    intro hz
    have hh := c.curve t
    simp [hz] at hh
  exact (mul_eq_zero.mp (show z t * ((E-F) (x t)) = 0 from congrFun hv t)).resolve_left hz

theorem coeff_distinct {i : ℕ} (hb : b < N) (hi : i < N) (e : b ≡ p*a [MOD N])
    (hne : i ≠ b) : coeff p N i a = 0 := by
  apply zero_other
  intro t _ he
  have hx : i ≡ b [MOD N] := by
    apply Nat.ModEq.trans _ e.symm
    rw [← he]
    simp [Nat.ModEq]
  exact hne (by simpa only [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hb] using hx)


variable [CharP K p]

theorem Chart.short (c : Chart N x z) (hp : p.Prime) (ho : Odd p) (hn : N < p)
    (D E : Derivation ℤ K K) (hD : dual N a x z D) (hE : dual N b x z E)
    (hb : 2*b < N) (e : b ≡ p*a [MOD N]) :
    iterDer hp D = (ZMod.castHom (dvd_refl p) K (coeff p N b a)) • E := by
  apply c.separates
  intro i hi hi'
  have ho' : Odd N := ⟨g,c.size⟩
  rw [restricted_trace hp ho D x z c.curve hn ho' hi hi' hD]
  have hs (u : K) : traceForm x z i ((u • E : Derivation ℤ K K) ∘ x) =
      u * traceForm x z i (E ∘ x) := by
    unfold traceForm
    rw [mul_sum]
    apply sum_congr rfl
    intro t _
    change z t * x t^(i-1) * (u * E (x t)) = _
    simp only [Function.comp_apply]
    ring
  rw [hs,hE i hi hi']
  split
  next hh => subst i; rw [mul_one]
  next hh => rw [coeff_distinct (by omega) (by omega) e hh, map_zero,mul_zero]

theorem Chart.last (c : Chart N x z) (hp : p.Prime) (ho : Odd p) (hn : N < p)
    (D : Derivation ℤ K K) (hD : dual N a x z D)
    (hb : N < 2*b) (hb' : b < N) (e : b ≡ p*a [MOD N]) :
    iterDer hp D = 0 := by
  apply c.separates
  intro i hi hi'
  have ho' : Odd N := ⟨g,c.size⟩
  rw [restricted_trace hp ho D x z c.curve hn ho' hi hi' hD,
    coeff_distinct hb' (by omega) e (by omega)]
  simp [traceForm]

end MixedDerivatives
