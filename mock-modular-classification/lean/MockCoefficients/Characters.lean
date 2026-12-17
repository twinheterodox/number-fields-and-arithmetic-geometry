module

public import MockCoefficients.Dilation
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Algebra.Field.GeomSum

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


namespace Projection
open Complex
open scoped Classical
variable {q : ℕ}

def root (q : ℕ) := Complex.exp (2 * Real.pi * I / q)
def phase (q r j : ℕ) := root q ^ (r*j)

theorem primitive (hq : 0 < q) : IsPrimitiveRoot (root q) q :=
  Complex.isPrimitiveRoot_exp q hq.ne'

theorem ne (hq : 0 < q) : root q ≠ 0 := ((primitive hq).isUnit hq.ne').ne_zero

theorem equality (hq : 0 < q) (n r : ℕ) :
    root q ^ n = root q ^ r ↔ n ≡ r [MOD q] := by
  have h := (primitive hq).pow_eq_one
  refine ⟨fun e => (primitive hq).pow_inj (Nat.mod_lt _ hq) (Nat.mod_lt _ hq) ?_,
    Arcs.periodic h⟩
  rwa [Arcs.periodic h (Nat.mod_modEq n q),Arcs.periodic h (Nat.mod_modEq r q)]

theorem orthogonal (hq : 0 < q) (n r : ℕ) :
    (∑ j ∈ range q, (phase q r j)⁻¹ * phase q n j) =
      if n ≡ r [MOD q] then (q:ℂ) else 0 := by
  let z := root q ^ n / root q ^ r
  have hz : z ^ q = 1 := by
    unfold z
    rw [div_pow,← pow_mul,← pow_mul,mul_comm n,mul_comm r,
      pow_mul,pow_mul,(primitive hq).pow_eq_one,one_pow,one_pow,div_one]
  have he : z = 1 ↔ n ≡ r [MOD q] :=
    (div_eq_one_iff_eq (pow_ne_zero _ (ne hq))).trans (equality hq _ _)
  have hs (j : ℕ) : (phase q r j)⁻¹ * phase q n j = z ^ j := by
    unfold z phase
    rw [div_pow,pow_mul,pow_mul,div_eq_mul_inv,mul_comm]
  simp_rw [hs]
  split_ifs with h
  · simp [he.mpr h]
  · rw [geom_sum_eq (mt he.mp h),hz,sub_self,zero_div]

def average (q r : ℕ) (x : ℕ → ℂ) :=
  (q:ℂ)⁻¹ * ∑ j ∈ range q, (phase q r j)⁻¹ * x j

theorem coefficient (hq : 0 < q) (n r : ℕ) (a : ℂ) :
    average q r (fun j => phase q n j * a) = if n ≡ r [MOD q] then a else 0 := by
  simp only [average,← mul_assoc,← sum_mul,orthogonal hq]
  split_ifs <;> simp [hq.ne']

theorem opposite (hq : 0 < q) (n r : ℕ) (a : ℂ) :
    average q r (fun j => (phase q n j)⁻¹ * a) =
      if n+r ≡ 0 [MOD q] then a else 0 := by
  have e : average q r (fun j => (phase q n j)⁻¹ * a) =
      average q (n+r) (fun j => phase q 0 j * a) := by
    simp [average,phase,add_mul,pow_add,mul_assoc]
  rw [e,coefficient hq]
  simp [Nat.ModEq.comm (a := 0)]

end Projection

end MockCoefficients
