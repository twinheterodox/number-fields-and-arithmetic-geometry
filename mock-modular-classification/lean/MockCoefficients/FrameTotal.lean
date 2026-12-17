module

public import MockCoefficients.FrameClearing
public import MockCoefficients.FrameMoment

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Minors Monodromy PowerSeries
variable {R : Type} [CommRing R] {q : ℕ} [NeZero q]
variable {ρ : R →+* ℂ} {v : (PowerSeries R)ˣ}

def fullFactor (p : ℕ) (B : PowerSeries ℂ) (q : ℕ) := factor p B (wr P Q) * shield q

def cleared (ρ : R →+* ℂ) (v : (PowerSeries R)ˣ) (p h q : ℕ)
    (B f : PowerSeries ℂ) (i : ℕ) :=
  -(packet (send ρ v) p h B (wr P Q) f (i+1) * average q (i+1))

theorem clear_corrected (hv : X * (send ρ v).val * P = Q) (p h q : ℕ) [NeZero q]
    (B f : PowerSeries ℂ) (i : ℕ) :
    fullFactor p B q ^ (i+1) * corrected ρ v h q f i = cleared ρ v p h q B f i := by
  rw [fullFactor,mul_pow,corrected,cleared,packet,← clear_moment hv,mul_neg,mul_mul_mul_comm]

theorem fullFactor_ne (hv : X * (send ρ v).val * P = Q) (p : ℕ) {B : PowerSeries ℂ}
    (hb : B ≠ 0) (q : ℕ) [NeZero q] : fullFactor p B q ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ (wr_ne hv))) (shield_ne q)

def fullCut (ρ : R →+* ℂ) (v : (PowerSeries R)ˣ) (p h q : ℕ)
    (B f : PowerSeries ℂ) (j N : ℕ) :=
  ∑ u ∈ (choices j N).filter (fun u => indexTotal u ≤ N),
    fullFactor p B q ^ (N - indexTotal u) * ∏ i, cleared ρ v p h q B f (u i)

theorem clear_total (hv : X * (send ρ v).val * P = Q) (p h q : ℕ) [NeZero q]
    (B f : PowerSeries ℂ) (j N : ℕ) :
    fullFactor p B q ^ N * totalCut (corrected ρ v h q f) j N =
      fullCut ρ v p h q B f j N := by
  rw [totalCut,mul_sum,fullCut]
  apply sum_congr rfl
  intro u hu
  have he : N - indexTotal u + indexTotal u = N := Nat.sub_add_cancel (mem_filter.mp hu).2
  simp_rw [← clear_corrected hv,prod_mul_distrib,prod_pow_eq_pow_sum]
  rw [← mul_assoc,← pow_add]
  exact congrArg (fun n => fullFactor p B q ^ n * ∏ i, corrected ρ v h q f (u i)) he.symm

end FrameSpan
end MockCoefficients
