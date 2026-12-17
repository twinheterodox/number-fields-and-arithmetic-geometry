module

public import MockCoefficients.Xi

@[expose] public section
noncomputable section
namespace MockCoefficients
open Function


namespace Arcs
open Complex Filter MeasureTheory Set
open UpperHalfPlane hiding I
open scoped Matrix Modular MatrixGroups ModularForm Topology Classical

open scoped Manifold

variable {Γ : Subgroup Change} [Γ.FiniteIndex] {k d : ℕ} {H : ℂ → ℂ}

theorem zero_if_vanishing (h : Invariant Γ k H) (hc : Continuous (restrictH H))
    (hm : ∀ g, AtCuspMeromorphic (atCusp k H g)) (hx : Expansion 1 d (restrictH H))
    (ha : ∀ n, laurent H d n = 0) : restrictH H = 0 := by
  have hb : IsBoundedAtImInfty (restrictH H) := by
    by_contra hn
    have hp : ¬ IsBoundedAtImInfty (atCusp k H 1) := by
      simpa [atCusp,SlashAction.slash_one] using hn
    obtain ⟨q,r,hq,hr⟩ := pole_lemma (d := d) h hc hm ⟨1,hp⟩ hx.per hx.hol hx.bdd
    obtain ⟨N,hN⟩ := eventually_atTop.mp hr
    exact hN (r + q*N) (by have := Nat.le_mul_of_pos_left N hq; omega)
      (by simp [Nat.ModEq]) (ha _)
  have he (n : ℕ) : entry 1 d (restrictH H) n = 0 := by
    by_cases hn : n < d
    · exact by_contra fun e => hx.pole hn e hb
    have e := ha (n-d)
    unfold laurent at e
    rw [Nat.sub_add_cancel (by omega : d ≤ n)] at e
    exact e
  funext z
  have hs := hasSum_qExpansion hx.width hx.per hx.hol hx.bdd z
  unfold entry at he
  simp_rw [he,zero_smul] at hs
  have e := hs.unique hasSum_zero
  exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero d (Periodic.qParam_ne_zero _))

namespace Family
variable {ι : Type} [Fintype ι] (V : Family ι Γ k)

/-- The positive Fourier rows alone are faithful on the zero-constant
subspace. A nonzero principal part would force a nonvanishing progression. -/
theorem faithful (hi : LinearIndependent ℂ (fun i => restrictH (V.F i)))
    (hz : ∀ i, laurent (V.F i) V.d 0 = 0) :
    LinearIndependent ℂ fun i n => V.positive n i := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have ht : restrictH (V.total c) = 0 := by
    refine zero_if_vanishing (d := V.d) (V.invariant c) (V.continuous c)
      (fun g => (V.localEntry c g 0).1.meromorphic) (V.atInfinity c 0).1 ?_
    rintro (_ | n)
    · change entry 1 V.d (restrictH (V.total c)) (0+V.d) = 0
      rw [V.restrict_total,(entry_sum Finset.univ _ c zero_lt_one V.atInf _).2]
      exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left (hz i) _
    rw [(V.atInfinity c n).2]
    simpa [Density.row,Finset.sum_apply,mul_comm] using congrFun hc n
  rw [V.restrict_total] at ht
  exact Fintype.linearIndependent_iff.mp hi _ ht

end Family
end Arcs

end MockCoefficients
