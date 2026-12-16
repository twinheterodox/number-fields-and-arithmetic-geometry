module

public import MixedDerivatives.Product
public import MixedDerivatives.OrbitLaw

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset

section
variable {g N : ℕ} {K : Type*} [CommRing K]

theorem integral_product (x z : Fin g → K) (D : Derivation ℤ K K)
    (hs : N = 2*g+1) (hg : 0 < g) (h : Jet.dualAt N 1 x z D) :
    traceForm x z (g+1) (D ∘ x) = (-1:K)^(g+1) * ∏ t, x t := by
  let v := fun t => z t * D (x t)
  have he (j : ℕ) (hj : j < g) : (∑ t, v t * x t^j) = if j = 0 then 1 else 0 := by
    have h' := h (j+1) (by omega) (by omega)
    simp only [traceForm,Nat.add_sub_cancel,Function.comp_apply,
      Nat.succ_inj] at h'
    rw [← h']
    apply sum_congr rfl
    intro t _
    unfold v
    ring
  have ht := weighted_remainder x v 0 he univ (by simp)
  have hz (t : Fin g) : (∏ u, (x t - x u)) = 0 :=
    prod_eq_zero (mem_univ t) (sub_self _)
  simp only [hz,mul_zero,sum_const_zero,card_univ,Fintype.card_fin,zero_add,
    ↓reduceIte, hg,true_and,prod_neg] at ht
  have hu : (∑ t, v t * x t^g) = -((-1:K)^g * ∏ t, x t) := eq_neg_of_add_eq_zero_left ht.symm
  rw [pow_succ, show (-1:K)^g * -1 * (∏ t, x t) = -((-1:K)^g * ∏ t, x t) by ring,← hu]
  simp only [traceForm, Nat.add_sub_cancel,Function.comp_apply,v]
  apply sum_congr rfl
  intro t _
  ring


end
open Jet
variable {R K : Type} [CommRing R] [Field K] {p N l g : ℕ}
    {r : Reduction R K p} {x z : Fin g → R} {s : ℕ → ℕ} {F : Fields R}

variable [CharP K p]
open scoped IsMulCommutative

structure Divisor (N : ℕ) (r : Reduction R K p) (x z : Fin g → R) : Prop where
  size : N = 2*g+1
  localUnits : ∀ a : ℕ, ¬p ∣ a → IsUnit (a:R)
  points : Function.Injective (r.map ∘ x)
  curve : ∀ t, z t^2*(x t^N-1) = 1
  coordinates : ∀ E : Derivation ℤ K K, (∀ t, E (r.map (x t)) = 0) → E = 0

omit [CharP K p] in
theorem Divisor.model (c : Divisor N r x z) (h : Shape p N l s)
    (hd : ∀ i ≤ l, dualAt N (s i) x z (F.field i)) :
    Model N l r x z s F :=
  ⟨h,c.size,c.localUnits,c.points,c.curve,c.coordinates,hd⟩

def powers (i : ℕ) := 2^i

theorem doubling_shape (hp : p.Prime) (hl : 1 ≤ l)
    (hn : 2^(l+2)-1 < p) (he : p ≡ 2 [MOD 2^(l+2)-1]) :
    Shape p (2^(l+2)-1) l powers := by
  have h4 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ l+1 by omega)
  have hh : 2^(l+2) = 2*2^(l+1) := pow_succ' 2 _
  refine ⟨hp,hp.odd_of_ne_two (by omega),hn,fun i _ => Nat.one_le_pow _ _ (by decide),
    ?_,?_,?_,?_,?_⟩
  · intro i hi
    have hm := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ l+1 by omega)
    rw [powers,← pow_succ']
    omega
  · rw [powers,hh];omega
  · rw [powers,hh];omega
  · intro i _
    rw [powers,powers,pow_succ' 2 i]
    exact he.symm.mul_right _
  · rw [powers,powers,pow_zero]
    apply Nat.ModEq.trans _ (he.symm.mul_right _)
    rw [← hh]
    exact Nat.modEq_iff_dvd.mpr (by
      rw [Nat.cast_sub (by omega : 1 ≤ 2^(l+2))])

def basisVec (i j : ℕ) : R := if j=i then 1 else 0

theorem basisForm (x z : Fin g → R) {a N : ℕ} (ha : 1 ≤ a) (ha' : a < N)
    (D : Derivation ℤ R R) :
    integralForm N x z (basisVec a) 0 D = traceForm x z a (D ∘ x) := by
  simp [integralForm,basisVec,ha,ha']

theorem basis_constant (D : Derivation ℤ R R) (a j : ℕ) : D (basisVec a j) = 0 := by
  unfold basisVec
  split
  · exact D.map_one_eq_zero
  · exact map_zero _
end MixedDerivatives
