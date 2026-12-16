module

public import MixedDerivatives.StretchFlow
public import MixedDerivatives.SplitGraph

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset

namespace Jet
open PowerSeries
variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {p : ℕ} {D : Derivation ℤ R R}
local notation "cf" => PowerSeries.coeff

variable {K ι : Type*} [Field K] [Fintype ι] [CharP K p] {N a : ℕ} {x z : ι → R}

def dualAt (N a : ℕ) (x z : ι → R) (D : Derivation ℤ R R) : Prop :=
  ∀ i : ℕ, 1 ≤ i → 2*i < N → traceForm x z i (D ∘ x) = if i=a then 1 else 0

omit [IsDomain R] [CharZero R] [Fintype ι] in
theorem curve_map {B : Type*} [CommRing B] (F : R →+* B)
    (hc : ∀ t, z t^2*(x t^N-1) = 1) (t : ι) :
    (F ∘ z) t^2*((F ∘ x) t^N-1) = 1 := by
  simpa only [Function.comp_apply,map_mul,map_pow,map_sub,map_one] using congrArg F (hc t)

omit [IsDomain R] [CharZero R] in
theorem dual_map {B : Type*} [CommRing B] (F : R →+* B)
    (hd : dualAt N a x z D) {i : ℕ} (hi : 1 ≤ i) (hi' : 2*i < N) (u : B) :
    traceForm (F ∘ x) (F ∘ z) i (fun t => u * F (D (x t))) = if i=a then u else 0 := by
  have hh := congrArg (fun e => u * F e) (hd i hi hi')
  simp only [traceForm,Function.comp_apply,map_sum,map_mul,map_pow,mul_sum] at *
  convert hh using 1
  · exact sum_congr rfl fun t _ => by ring
  · split <;> simp

theorem Smooth.path [Field.FG K] (s : Smooth p D) (r : Reduction R K p)
    (hc : ∀ t, z t^2*(x t^N-1) = 1) (hd : dualAt N a x z D) :
    Nonempty (SecondPath p N (diff R p) (read R s.prime) (s.arc ∘ x) (s.arc ∘ z)) := by
  obtain ⟨φ,hφ⟩ := graph_lift r s.prime
  let F := (stretched s.prime φ).comp s.arc
  let u : S R p := cut p (X^(p-1))
  have h (v : R) : ∃ w : S R p, s.arc v ^ p = F v + p*w ∧
      s.arc v ^ (p-1) * diff R p (s.arc v) = u * F (D v) + diff R p w := by
    obtain ⟨w,hw,hw'⟩ := tangent s.prime φ r hφ (s.taylor v)
    rw [s.change_motion] at hw'
    exact ⟨w,hw,hw'⟩
  choose w hw hw' using h
  refine ⟨⟨F ∘ x,F ∘ z,fun t => u * F (D (x t)),w ∘ x,w ∘ z,curve_map F hc,?_,
    fun t => hw (x t),fun t => hw (z t),fun t => hw' (x t),?_⟩⟩
  · intro t
    have hh := variation s.prime φ (s.taylor (x t))
    rw [s.change_motion] at hh
    exact hh
  · intro i hi hi'
    rw [dual_map F hd hi hi']
    split
    · have hh : p-1 < p^2-1 := by
        have hpos := s.prime.pos
        have := lt_mul_of_one_lt_right s.prime.pos s.prime.one_lt
        rw [sq]; omega
      unfold u
      rw [read_cut,coeff_X_pow]
      simp [hh.ne']
    · exact map_zero _
end Jet
end MixedDerivatives
