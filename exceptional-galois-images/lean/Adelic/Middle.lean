module

public import Adelic.Weil
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.Normal.Closure

@[expose] public section
noncomputable section
namespace Adelic
open Signed
open scoped Classical

/-- Every degree is normalized by the same power q^b. The signed
multiplicities outside the middle are those from the lower degrees.
The input traces are the rational normalized point-count differences. -/
structure CountsAt {q b : ℕ} (U : Fibre q b) (m : ℕ) (c : ℕ → ℚ) where
  signed : Qbar →₀ ℤ
  lower : Qbar →₀ ℤ
  decomp : ∀ x, signed x = (m:ℤ) * (U.values.count x : ℤ) + lower x
  weight : ∀ x, lower x ≠ 0 → ∀ e : Qbar →+* ℂ, ‖e x‖ < 1
  traces : ∀ n, trace signed (n+1) = (c n : Qbar)

namespace CountsAt
variable {q b m : ℕ} {U U' : Fibre q b} {c : ℕ → ℚ} (F : CountsAt U m c) (F' : CountsAt U' m c)

include F F' in
theorem conjugate (σ : GQ) (x : Qbar) (hx : x ≠ 0) : F.signed x = F'.signed (σ x) := by
  rw [← Finsupp.mapDomain_apply_of_injective σ.injective F.signed x]
  apply positive _ _ ((map_ne_zero σ).mpr hx)
  intro n
  have hh : trace (F.signed.mapDomain σ) (n+1) = σ (trace F.signed (n+1)) := by
    unfold trace
    rw [Finsupp.sum_mapDomain_index_inj σ.injective]
    simp only [Finsupp.sum,map_sum,map_mul,map_intCast,map_pow]
  rw [hh,F.traces,F'.traces,map_ratCast]

include F in
theorem middle (e : Qbar →+* ℂ) (x : Qbar) (hx : ‖e x‖ = 1) :
    F.signed x = (m:ℤ) * (U.values.count x : ℤ) := by
  rw [F.decomp,add_eq_left]
  exact of_not_not fun hn => (F.weight x hn e).ne hx

include F F' in
theorem unique (hm : 0 < m) (σ : GQ) : U.values.map σ = U'.values := by
  let e : Qbar →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := Qbar) (M := ℂ)).toRingHom
  apply Multiset.ext.mpr
  intro y
  obtain ⟨x,rfl⟩ := σ.surjective y
  rw [Multiset.count_map_eq_count' _ _ σ.injective]
  let j := e.comp σ.toRingEquiv.toRingHom
  by_cases hw : ‖j x‖ = 1
  · have hn : x ≠ 0 := by intro he; simp [he] at hw
    have h := F.conjugate F' σ x hn
    rw [F.middle j x hw,F'.middle e (σ x) hw] at h
    exact_mod_cast mul_left_cancel₀ (show (m:ℤ) ≠ 0 by omega) h
  · have h₁ : x ∉ U.values := fun hx => hw (U.weight hx j)
    have h₂ : σ x ∉ U'.values := fun hx => hw (U'.weight hx e)
    rw [Multiset.count_eq_zero.mpr h₁,Multiset.count_eq_zero.mpr h₂]

end CountsAt

def pairValues (s : Multiset Qbar) := s.bind fun x => s.map (fun y => x*y)

/-- In G₂ the two orders of each off-diagonal pair account for
two copies of the exterior square, which splits as 7 plus 14. -/
def Decomposes (k : Kind) (s t : Multiset Qbar) : Prop :=
  match k with
  | .eEight => s = t
  | .gTwo => pairValues s = s.map (fun x => x*x) + 2 • (s+t)

namespace Decomposes
variable {k : Kind} {s t t' : Multiset Qbar}

theorem unique (h : Decomposes k s t) (h' : Decomposes k s t') : t = t' := by
  cases k with
  | eEight => exact Eq.trans (Eq.symm h) h'
  | gTwo =>
    apply Multiset.ext.mpr
    intro x
    have he := congrArg (Multiset.count x) (Eq.trans (Eq.symm h) h')
    simp only [Multiset.count_add,Multiset.count_nsmul] at he
    omega

theorem map (h : Decomposes k s t) (σ : GQ) : Decomposes k (s.map σ) (t.map σ) := by
  cases k with
  | eEight => exact congrArg _ (show s = t from h)
  | gTwo =>
    have he := congrArg (Multiset.map σ) (show pairValues s = _ from h)
    simp only [Decomposes,pairValues,Multiset.map_bind,Multiset.bind_map,Multiset.map_map,
      Multiset.map_add,Multiset.map_nsmul,Function.comp_def,map_mul] at he ⊢
    exact he

theorem pair (h : Decomposes k s t) {z : Qbar} (hz : z ∈ t) :
    z ∈ s ∨ ∃ x ∈ s, ∃ y ∈ s, x*y = z := by
  cases k with
  | eEight => exact Or.inl ((show s = t from h).symm ▸ hz)
  | gTwo =>
    right
    have hh : z ∈ pairValues s := by
      rw [show pairValues s = _ from h]
      exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_nsmul.mpr ⟨by decide,
        Multiset.mem_add.mpr (Or.inr hz)⟩))
    simpa only [pairValues,Multiset.mem_bind,Multiset.mem_map] using hh

end Decomposes
end Adelic
