module

public import MockCoefficients.MinorSelect
public import Mathlib.RingTheory.PowerSeries.Basic

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function Matrix Module
open scoped Classical

open PowerSeries
variable {I J K : Type} [Fintype I] [Fintype J] [Field K] {X : ℕ}

def cut (X : ℕ) (f : PowerSeries K) (n : Fin (X+1)) : K := coeff n.val f

def table (X : ℕ) (f : I → PowerSeries K) : Matrix I (Fin (X+1)) K :=
  Matrix.of fun i => cut X (f i)

def Cleared (X D : ℕ) (f : PowerSeries K) :=
  ∀ n ≤ X, IsIntegral ℤ ((D:K) * coeff n f)

variable {f g : PowerSeries K} {D E : ℕ}

theorem Cleared.mul (hf : Cleared X D f) (hg : Cleared X E g) :
    Cleared X (D*E) (f*g) := by
  intro n hn
  rw [coeff_mul,Nat.cast_mul,Finset.mul_sum]
  apply IsIntegral.sum
  intro ij hij
  have he := Finset.mem_antidiagonal.mp hij
  rw [mul_mul_mul_comm]
  exact (hf ij.1 (by omega)).mul (hg ij.2 (by omega))

theorem Cleared.pow (hf : Cleared X D f) (r : ℕ) :
    Cleared X (D^r) (f^r) := by
  induction r with
  | zero =>
    rw [pow_zero,pow_zero]
    intro n _
    rw [Nat.cast_one,one_mul,coeff_one]
    split
    · exact isIntegral_one
    · exact isIntegral_zero
  | succ r ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul hf

theorem Cleared.dvd (hf : Cleared X D f) (he : D ∣ E) : Cleared X E f := by
  obtain ⟨t,rfl⟩ := he
  intro n hn
  rw [Nat.cast_mul,mul_comm (D:K),mul_assoc]
  exact (isIntegral_natCast _).mul (hf n hn)

theorem range_bound (a : J → Fin (X+1) → K) :
    finrank K (Submodule.span K (Set.range a)) ≤ Fintype.card J := by
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le a

theorem close_cut {F : I → PowerSeries K} {q e k : ℕ} (W : J → PowerSeries K)
    (hD : ∀ i, Cleared X D (F i)) (hk : Fintype.card J + k ≤ Fintype.card I)
    (h : ∀ i, ∃ R : PowerSeries K, Cleared X 1 R ∧
      cut X ((D:K) • F i - (q:K)^e • R) ∈ Submodule.span K (Set.range (cut X ∘ W))) :
    CloseRows (table X F) D q e k := by
  choose R hR he using h
  let B := table X R
  let A := (D:K) • table X F - (q:K)^e • B
  let S := Submodule.span K (Set.range (cut X ∘ W))
  have hb (i : I) (j : Fin (X+1)) : IsIntegral ℤ (B i j) := by
    have he' := hR i j.val (Nat.le_of_lt_succ j.isLt)
    rw [Nat.cast_one,one_mul] at he'
    exact he'
  refine ⟨A,B,S,(sub_add_cancel _ _).symm,?_,hb,?_,
    (Nat.add_le_add_right (range_bound (cut X ∘ W)) k).trans hk⟩
  · intro i j
    exact (hD i j.val (Nat.le_of_lt_succ j.isLt)).sub (((isIntegral_natCast q).pow e).mul (hb i j))
  · intro i
    have hrow : A.row i = cut X ((D:K) • F i - (q:K)^e • R i) := by
      funext j
      simp [A,B,table,Matrix.row,cut]
    rw [hrow]
    exact he i

end Minors
end MockCoefficients
