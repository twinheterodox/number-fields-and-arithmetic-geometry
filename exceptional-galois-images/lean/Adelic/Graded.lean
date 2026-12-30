module

public import Adelic.Covers

@[expose] public section
noncomputable section
namespace Adelic
open Finset Signed
open scoped Classical

theorem Kind.small (k : Kind) : 2*k.half ≤ 58 := by cases k <;> decide

/-- Normalized odd compact supports. In the triangle of Yun (4.15)
the adjacent terms are IC in degree j and the correction in degree
j-1, where j is measured from the middle. -/
structure Graded {q b : ℕ} (U : Fibre q b) (m : ℕ) (c : ℕ → ℚ) where
  mult : ℕ → Qbar →₀ ℕ
  signed : Qbar →₀ ℤ
  ic : ℤ → Prop
  correction : ℤ → Prop
  degree : ∀ j, ic j → j = 0
  support : ∀ j, correction j → j ≤ -2
  triangle : ∀ i x, mult i x ≠ 0 → ic ((i:ℤ)-2*b) ∨ correction ((i:ℤ)-2*b-1)
  middle : ∀ x, mult (2*b) x = m * U.values.count x
  deligne : ∀ i < 2*b, ∀ x, mult i x ≠ 0 → ∀ e : Qbar →+* ℂ, ‖e x‖ < 1
  alternation : ∀ x, signed x = ∑ i ∈ range (4*b+1), (-1:ℤ)^i * (mult i x : ℤ)
  traceFormula : ∀ n, trace signed (n+1) = (c n : Qbar)

namespace Graded
variable {q b m : ℕ} {U : Fibre q b} {c : ℕ → ℚ} (A : Graded U m c)

theorem vanish (i : ℕ) (hi : 2*b < i) (x : Qbar) : A.mult i x = 0 := by
  by_contra h
  rcases A.triangle i x h with h'|h'
  · have := A.degree _ h'
    omega
  · have := A.support _ h'
    omega

def counts : CountsAt U m c where
  signed := A.signed
  lower := A.signed - (A.mult (2*b)).mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero
  decomp x := by rw [Finsupp.sub_apply,Finsupp.mapRange_apply,A.middle,Nat.cast_mul]; ring
  weight x hx e := by
    by_contra hn
    have he : A.signed x = (A.mult (2*b) x : ℤ) := by
      rw [A.alternation,sum_eq_single_of_mem (2*b) (mem_range.mpr (by omega))]
      · rw [pow_mul,neg_one_sq,one_pow,one_mul]
      · intro i _ hi
        have hz : A.mult i x = 0 := by
          rcases lt_or_gt_of_ne hi with hl|hu
          · exact of_not_not fun h => hn (A.deligne i hl x h e)
          exact A.vanish i hu x
        rw [hz,Nat.cast_zero,mul_zero]
    rw [Finsupp.sub_apply,Finsupp.mapRange_apply,he,sub_self] at hx
    exact hx rfl
  traces := A.traceFormula

end Graded

/-- Geometric Frobenius on the middle degree. The elements on the
arithmetic side have the inverse spectrum. -/
structure ClosedPoint (k : Kind) (q : ℕ) (c : ℕ → ℚ) where
  faithful : Fibre q k.half
  project : Compactification faithful
  odd : Graded faithful (2^k.rank) c
  adj : Slots k → Qbar
  decomposition : Decomposes k faithful.values (listValues adj)
  dual : (listValues adj).map Inv.inv = listValues adj

namespace ClosedPoint
variable {q : ℕ} {k : Kind} {c : ℕ → ℚ} (P : ClosedPoint k q c)

def arithmetic : GoodPoint k q k.half (2^k.rank) c where
  faithful := P.faithful
  project := P.project
  counts := P.odd.counts
  adj i := (P.adj i)⁻¹
  decomposition := by
    have he : listValues (fun i => (P.adj i)⁻¹) = (listValues P.adj).map Inv.inv := by
      rw [listValues,listValues,Multiset.map_map]; rfl
    rw [he,P.dual]
    exact P.decomposition

end ClosedPoint
end Adelic
