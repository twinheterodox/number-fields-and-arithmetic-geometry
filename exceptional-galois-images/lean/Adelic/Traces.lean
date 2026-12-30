module

public import Adelic.Assembly
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

@[expose] public section
noncomputable section
namespace Adelic
open Finset

namespace Signed

variable {K : Type} [Field K] [CharZero K]

def trace (a : K →₀ ℤ) (n : ℕ) := a.sum fun x m => (m:K) * x^n

omit [CharZero K] in
theorem trace_on {a : K →₀ ℤ} {s : Finset K} (ha : a.support ⊆ s) (n : ℕ) :
    trace a n = ∑ x : s, (a x : K)*x.val^n := by
  rw [trace,Finsupp.sum_of_support_subset _ ha _ (by simp)]
  exact (sum_attach s _).symm

theorem determine {a b : K →₀ ℤ} (h : ∀ n, trace a n = trace b n) : a = b := by
  classical
  let s := a.support ∪ b.support
  let e := (Fintype.equivFin s).symm
  let f (i : Fin (Fintype.card s)) : K := (e i).val
  let v (i : Fin (Fintype.card s)) : K := (a (f i) : K) - b (f i)
  have he : v = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      (f := f) (Subtype.val_injective.comp e.injective)
    intro j
    have hj := h j.val
    rw [trace_on (s := s) subset_union_left,trace_on (s := s) subset_union_right,
      ← Equiv.sum_comp e,← Equiv.sum_comp e (fun x : s => (b x : K)*x.val^j.val)] at hj
    simp only [v,sub_mul,sum_sub_distrib]
    exact sub_eq_zero.mpr hj
  ext x
  by_cases hx : x ∈ s
  · obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
    have hi' : f i = x := congrArg Subtype.val hi
    have hz : (a (f i) : K) - b (f i) = 0 := congrFun he i
    rw [hi'] at hz
    exact_mod_cast sub_eq_zero.mp hz
  · simp only [s,mem_union,Finsupp.mem_support_iff,not_or,not_not] at hx
    exact hx.1.trans hx.2.symm

def Integral (a : K →₀ ℤ) : Prop := ∀ n, ∃ m : ℤ, trace a n = m

theorem invariant {a : K →₀ ℤ} (h : Integral a) (σ : K ≃ₐ[ℚ] K) (x : K) :
    a (σ x) = a x := by
  have he : a = a.mapDomain σ := by
    apply determine
    intro n
    have hh : trace (a.mapDomain σ) n = σ (trace a n) := by
      unfold trace
      rw [Finsupp.sum_mapDomain_index_inj σ.injective]
      simp only [Finsupp.sum,map_sum,map_mul,map_intCast,map_pow]
    obtain ⟨m,hm⟩ := h n
    rw [hh,hm,map_intCast]
  exact (congrArg (fun b : K →₀ ℤ => b (σ x)) he).trans
    (Finsupp.mapDomain_apply_of_injective σ.injective _ x)

open Polynomial

abbrev Qbar := AlgebraicClosure ℚ

theorem orbit {a : Qbar →₀ ℤ} (h : Integral a) {x : Qbar} (hx : a x ≠ 0)
    {m : ℕ} (hm : 0 < m) (ho : IsPrimitiveRoot x m) : m.totient ≤ a.support.card := by
  have : NeZero (m:ℚ) := ⟨by exact_mod_cast hm.ne'⟩
  rw [← ho.card_primitiveRoots]
  apply Finset.card_le_card
  intro y hy
  have he := (mem_primitiveRoots hm).mp hy
  have hi := cyclotomic.irreducible_rat hm
  have hp : aeval x (minpoly ℚ y) = 0 := by
    rw [← he.minpoly_eq_cyclotomic_of_irreducible hi,
      ho.minpoly_eq_cyclotomic_of_irreducible hi,minpoly.aeval]
  obtain ⟨σ,rfl⟩ := minpoly.exists_algEquiv_of_root
    (Algebra.IsAlgebraic.isAlgebraic y) hp
  rw [Finsupp.mem_support_iff,invariant h]
  exact hx

/-- A uniform multiple without an inverse-totient estimate. -/
theorem exponent {m D : ℕ} (hm : 0 < m) (hd : m.totient ≤ D) :
    m ∣ (2*D).factorial := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hk
  cases k with
  | zero => simp
  | succ k =>
    have h := (Nat.le_of_dvd (Nat.totient_pos.mpr hm)
      (Nat.totient_dvd_of_dvd hk)).trans hd
    rw [Nat.totient_prime_pow_succ hp] at h
    apply Nat.dvd_factorial (Nat.pow_pos hp.pos)
    rw [pow_succ]
    calc
      _ ≤ p^k * (2*(p-1)) := Nat.mul_le_mul_left _ (by have := hp.two_le; omega)
      _ = 2*(p^k*(p-1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 h

end Signed
end Adelic
