module

public import MixedDerivatives.Coordinates
public import MixedDerivatives.Coefficients

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset


variable {K : Type*} [Field K] {p N g a b : ℕ}

def contraction (N : ℕ) (x z : Fin g → K) (d : ℕ → K) (v : K)
    (E : Derivation ℤ K K) : K :=
  (∑ j ∈ Ico 1 N, d j * traceForm x z j (E ∘ x)) + E v

theorem contraction_smul (x z : Fin g → K) (d : ℕ → K) (v u : K)
    (E : Derivation ℤ K K) :
    contraction N x z d v (u • E) = u * contraction N x z d v E := by
  simp only [contraction,traceForm,Function.comp_apply,smul_apply,smul_eq_mul,mul_add,
    mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro t _
  ring

variable [CharP K p] {x z : Fin g → K}

theorem Chart.cartier (c : Chart N x z) (hp : p.Prime) (ho : Odd p) (hn : N < p)
    (E : Derivation ℤ K K) (hE : dual N a x z E)
    (hb : 1 ≤ b) (hb' : b < N) (e : b ≡ p*a [MOD N])
    (d : ℕ → K) (hd : ∀ j, E (d j) = 0) (v : K) :
    contraction N x z d v (iterDer hp E) - E^[p-1] (contraction N x z d v E) =
      d b * ZMod.castHom (dvd_refl p) K (coeff p N b a) := by
  have he : iterDer hp E ∘ x = E^[p] ∘ x := by funext t; exact iterDer_apply hp E _
  have hE' : E^[p-1] (E v) = E^[p] v := by
    rw [← Function.iterate_succ_apply,show (p-1).succ = p by have := hp.pos; omega]
  have ha (x y : K) : E^[p-1] (x+y) = E^[p-1] x + E^[p-1] y := by
    simpa only [pow_apply_eq_iterate] using!
      map_add ((E.toLinearMap : Module.End ℤ K)^(p-1)) x y
  unfold contraction
  rw [ha,hE',iterDer_apply, add_sub_add_right_eq_sub,he,derivative_sum,← sum_sub_distrib]
  have he' (j : ℕ) (hj : j ∈ Ico 1 N) := trace_cartier hp ho E x z c.curve hn
    (show Odd N from ⟨g,c.size⟩) (mem_Ico.mp hj).1 (mem_Ico.mp hj).2 hE
  simp only [const_rule E (hd _), ← mul_sub]
  rw [sum_eq_single_of_mem b (mem_Ico.mpr ⟨hb,hb'⟩),he' b (mem_Ico.mpr ⟨hb,hb'⟩)]
  intro i hi hne
  rw [he' i hi, coeff_distinct hb' (mem_Ico.mp hi).2 e hne,map_zero,mul_zero]

theorem prime_constant [NeZero p] (E : Derivation ℤ K K) (u : ZMod p) :
    E (ZMod.castHom (dvd_refl p) K u) = 0 := by
  rw [← ZMod.natCast_zmod_val u, map_natCast,Derivation.map_natCast]


theorem Chart.contract_last (c : Chart N x z) (hp : p.Prime) (ho : Odd p) (hn : N < p)
    (E : Derivation ℤ K K) (hE : dual N a x z E)
    (hb : N < 2*b) (hb' : b < N) (e : b ≡ p*a [MOD N])
    (d : ℕ → K) (hd : ∀ j, E (d j) = 0) (v : K) :
    E^[p-1] (contraction N x z d v E) =
      -(d b * ZMod.castHom (dvd_refl p) K (coeff p N b a)) := by
  have h := c.cartier hp ho hn E hE (by omega : 1 ≤ b) hb' e d hd v
  rw [c.last hp ho hn E hE hb hb' e] at h
  have hz : contraction N x z d v 0 = 0 := by simp [contraction,traceForm]
  rw [hz,zero_sub] at h
  rw [← h,neg_neg]

theorem Chart.contract_next (c : Chart N x z) (hp : p.Prime) (ho : Odd p) (hn : N < p)
    (E F : Derivation ℤ K K) (hE : dual N a x z E) (hF : dual N b x z F)
    (hb : 1 ≤ b) (hb' : 2*b < N) (e : b ≡ p*a [MOD N])
    (d : ℕ → K) (hd : ∀ j, E (d j) = 0) (v : K) :
    E^[p-1] (contraction N x z d v E) =
      ZMod.castHom (dvd_refl p) K (coeff p N b a) * (contraction N x z d v F - d b) := by
  have h := c.cartier hp ho hn E hE hb (by omega) e d hd v
  rw [c.short hp ho hn E F hE hF hb' e,contraction_smul] at h
  linear_combination -h

theorem multiple_power (hp : p.Prime) (E F : Derivation ℤ K K) (u : K)
    (hu : F u = 0) (he : iterDer hp E = u • F) (j : ℕ) (w : K) :
    E^[p*j] w = u^j * F^[j] w := by
  induction j generalizing w with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply,← iterDer_apply hp,he,smul_apply,smul_eq_mul,
      ih, const_rule F hu, Function.iterate_succ_apply, pow_succ, mul_assoc]

end MixedDerivatives
