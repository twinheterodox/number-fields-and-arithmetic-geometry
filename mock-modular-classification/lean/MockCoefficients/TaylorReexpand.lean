module

public import MockCoefficients.TaylorTriangle

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function
open scoped Classical

open PowerSeries
variable {R : Type} [CommRing R] {q e j N : ℕ}

theorem removed_term (v : (PowerSeries R)ˣ) (h m q : ℕ) (c : R) :
    removed q h (localTerm v h m c) =
      localTerm v h m c * (1 - project q ((displacement q v) ^ ((m:ℤ)-h)).val) := by
  rw [removed,tag_term,project_scale,mul_sub,mul_one]

theorem removed_expansion (v : (PowerSeries R)ˣ) (h M q : ℕ) (c : ℕ → R) :
    removed q h (reexpand v h M c) =
      ∑ m ∈ range M, localTerm v h m (c m) *
        (1 - project q ((displacement q v) ^ ((m:ℤ)-h)).val) := by
  simp_rw [← removed_term]
  simp only [removed,polarTag,reexpand,mul_sum,map_sum,sum_sub_distrib]

def localCorrection (v : (PowerSeries R)ˣ) (h M q : ℕ) (c : ℕ → R) :=
  correction (project q) (displacement q v) (range M)
    (fun m => localTerm v h m (c m)) (fun m => (m:ℤ)-h)

theorem cut_power (hq : q.Prime) (v : (PowerSeries R)ˣ) (h M : ℕ) (c : ℕ → R)
    (hn : q*(e+j) ≤ N+1) :
    (q : PowerSeries R)^e ∣ (removed q h (reexpand v h M c))^j -
      totalCut (localCorrection v h M q c) j N := by
  rw [removed_expansion]
  exact power_approximation (project q) (project_one R q) hq (rotate_order R q)
    (displacement_dvd q v) hn (range M) (fun m => localTerm v h m (c m)) (fun m => (m:ℤ)-h)

theorem finite_approximation (hq : q.Prime) {v : (PowerSeries R)ˣ}
    (hv : constantCoeff v.val = 1) (f : PowerSeries R) (h M : ℕ) :
    ∃ c, (∀ n < M, coeff n (reexpand v h M c) = coeff n f) ∧
      ∀ j e N : ℕ, q*(e+j) ≤ N+1 →
        (q : PowerSeries R)^e ∣ (removed q h (reexpand v h M c))^j -
          totalCut (localCorrection v h M q c) j N := by
  obtain ⟨c,hc⟩ := finite_reexpansion hv f h M
  exact ⟨c,hc,fun _ _ _ hn => cut_power hq v h M c hn⟩

end Minors
end MockCoefficients
