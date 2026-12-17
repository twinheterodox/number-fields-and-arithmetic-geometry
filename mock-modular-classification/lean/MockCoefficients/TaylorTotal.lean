module

public import MockCoefficients.TaylorTrace
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function
open scoped Classical

variable {A B ι : Type} [CommRing A] [CommRing B] {q e N j : ℕ} {x : B}

def indexTotal (v : Fin j → ℕ) : ℕ := ∑ i, (v i + 1)

def choices (j N : ℕ) : Finset (Fin j → ℕ) :=
  Fintype.piFinset fun _ : Fin j => range N

def totalCut (f : ℕ → A) (j N : ℕ) : A :=
  ∑ v ∈ (choices j N).filter (fun v => indexTotal v ≤ N), ∏ i, f (v i)

theorem total_cut_dvd (hq : 0 < q) (hn : q*(e+j) ≤ N+1) (f : ℕ → A)
    (hf : ∀ n, (q:A)^((n+1)/q) ∣ f n) :
    (q:A)^e ∣ (∑ n ∈ range N, f n)^j - totalCut f j N := by
  rw [sum_pow']
  let S := choices j N
  let P : (Fin j → ℕ) → Prop := fun v => indexTotal v ≤ N
  let F : (Fin j → ℕ) → A := fun v => ∏ i, f (v i)
  change (q:A)^e ∣ (∑ v ∈ S, F v) - ∑ v ∈ S.filter P, F v
  rw [← sum_filter_add_sum_filter_not S P F,add_sub_cancel_left]
  apply Finset.dvd_sum
  intro v hv
  apply product_remainder univ (fun i => v i + 1) (fun i => f (v i)) hq
  · rw [card_univ,Fintype.card_fin]
    exact hn.trans (Nat.lt_of_not_ge (mem_filter.mp hv).2)
  · exact fun i _ => hf (v i)

def correction (p : B →+ A) (u : Bˣ) (s : Finset ι) (a : ι → A) (k : ι → ℤ) (n : ℕ) :=
  -(sample s a k (n+1) * moment p u (n+1))

theorem power_approximation (p : B →+ A) (hp : p 1 = 1) (hq : q.Prime) (hx : x^q = 1)
    {u : Bˣ} (hy : x-1 ∣ (u:B)-1) (hn : q*(e+j) ≤ N+1)
    (s : Finset ι) (a : ι → A) (k : ι → ℤ) :
    (q:A)^e ∣ (∑ i ∈ s, a i * (1 - p ((u ^ k i : Bˣ) : B)))^j -
      totalCut (correction p u s a k) j N := by
  let H := ∑ i ∈ s, a i * (1 - p ((u ^ k i : Bˣ) : B))
  let L := ∑ n ∈ range N, correction p u s a k n
  have hL : (q:A)^e ∣ H - L := by
    simp only [H,L,correction,sum_neg_distrib,sub_neg_eq_add]
    apply sample_expansion p hp hq hx hy _ s a k
    exact (Nat.mul_le_mul_left q (Nat.le_add_right e j)).trans hn
  have he := hL.trans ((Commute.all H L).sub_dvd_pow_sub_pow j)
  have ht := total_cut_dvd hq.pos hn (correction p u s a k)
    (fun n => dvd_neg.mpr ((moment_dvd p hq hx hy (n+1)).mul_left _))
  have hh : (q:A)^e ∣ H^j - L^j + (L^j - totalCut (correction p u s a k) j N) := dvd_add he ht
  rwa [sub_add_sub_cancel] at hh

end Minors
end MockCoefficients
