module

public import MockCoefficients.SubtractForms

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Jet
open Complex Projection Filter Function
open scoped ComplexConjugate Topology ContDiff Classical

open UpperHalfPlane hiding I
open Arcs Coordinates Finset
open scoped Modular ModularForm

variable {M r q w d : ℕ} {F G : ℂ → ℂ} {z : ℂ}
open ModularForm

theorem shadow_positive_index (h : WithShadow r F G) (c : CuspData w d F G)
    (hg : restrictH G ≠ 0) : ∃ n, 0 < n ∧ shadowCoeff w G n ≠ 0 := by
  by_contra! hh
  apply hg
  funext u
  have he := (c.series h).sum u u.im_pos
  have h0 (n : ℕ) : shadowCoeff w G n = 0 := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · exact c.no_constant h
    · exact hh n hn
  simp only [h0,zero_mul] at he
  exact he.unique hasSum_zero

theorem depleted_shadow_ne (h : WithShadow r F G) (c : CuspData w d F G)
    (hg : restrictH G ≠ 0) :
    ∀ᶠ q : ℕ in atTop, restrictH (G - projectedShadow w q 0 G) ≠ 0 := by
  obtain ⟨n,hn,he⟩ := shadow_positive_index h c hg
  filter_upwards [eventually_gt_atTop n] with q hq
  intro hz
  have hs := reverse_series h c (hn.trans hq) 0
  have hu : FourierAt w 0 (projectedShadow w q 0 G)
      (fun m => if m+0 ≡ 0 [MOD q] then shadowCoeff w G m else 0) := by
    simpa only [FourierAt,pow_zero,one_mul] using hs
  have hm := hu.coeff n
  have heq : restrictH (projectedShadow w q 0 G) = restrictH G :=
    (sub_eq_zero.mp (show restrictH G - restrictH (projectedShadow w q 0 G) = 0 from hz)).symm
  have hd : ¬ n+0 ≡ 0 [MOD q] := by
    simpa [Nat.modEq_zero_iff_dvd] using Nat.not_dvd_of_pos_of_lt hn hq
  rw [heq,ite_eq_right hd,entry,show clear w 0 (restrictH G) = restrictH G by funext u; simp [clear]] at hm
  exact he hm

theorem depleted_obstruction (h : Maass M r F G) (c : CuspData w d F G)
    (hg : restrictH G ≠ 0) :
    ∀ᶠ q : ℕ in atTop, ∃ V, tensorPrimitive r (bol r (F - project w q 0 F)) V ∧
      ¬ isBoundary (CongruenceSubgroup.Gamma (M*q^2)) (discrepancy V) := by
  filter_upwards [depleted_shadow_ne h.toWithShadow c hg,eventually_gt_atTop 0] with q hu hq
  exact (depleted_form h w hq).eichler_obstruction hu

end Jet
end MockCoefficients
