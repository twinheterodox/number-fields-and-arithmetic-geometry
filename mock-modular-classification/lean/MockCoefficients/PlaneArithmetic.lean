module

public import MockCoefficients.ClassDescent
public import MockCoefficients.CoefficientFormula
public import MockCoefficients.LowWeight

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Arithmetic

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open UpperHalfPlane ModularForm CongruenceSubgroup MatrixGroups LaurentSeries
open scoped Classical ModularForm Modular Manifold
open Arcs
variable {N : ℕ} [NeZero N] {k : ℤ} {f g : ℍ → ℂ}


open Jet Coordinates
variable {r : ℕ} {K : IntermediateField ℚ ℂ}

theorem allOver_rows_level (hf : Essential N ((r+2:ℕ):ℤ) f)
    (ha : AllOver K N (r+2) f) (n : ℤ) : rows N f n ∈ K := by
  by_cases hn : n < 0
  · have ht := ha.polar 1
    rw [SlashAction.slash_one] at ht
    exact negative_rows hf.weak ht n hn
  obtain ⟨d,hd,_,he⟩ := ha 1
  rw [SlashAction.slash_one] at hd he
  have hx := he (n.toNat + d)
  rw [entry_rows hd,Int.natCast_add,add_sub_cancel_right,Int.toNat_of_nonneg (le_of_not_gt hn)] at hx
  exact hx

theorem cusp_essential (u : CuspSpace N r) : Essential N ((r+2:ℕ):ℤ) (u : ℍ → ℂ) := by
  have hw := weak_gamma1 (N := N) u
  refine ⟨hw,Modular.invAt u,fun γ => ?_⟩
  let f : ℍ → ℂ := (u : ℍ → ℂ) ∣[((r+2:ℕ):ℤ)] γ
  have hd := hw.slash γ
  have hz : IsZeroAtImInfty f := CuspFormClass.zero_at_infty_slash u γ
  have hb := Filter.ZeroAtFilter.boundedAtFilter hz
  have he : Expansion N 0 f :=
    from_crop hd.period hd.holo (by rw [show crop N 0 f = f by funext z; simp [crop]]; exact hb)
  have hs := hasSum_qExpansion (level_pos N) hd.period hd.holo hb
  have hc := tendsto_nhds_unique (tendsto_atImInfty_of_hasSum_qExpansion (level_pos N) hs) hz
  have ht := entry_rows he 0
  rw [Int.natCast_zero,sub_zero] at ht
  change rows N f 0 = 0
  rw [← ht,entry,show clear N 0 f = f by funext z; simp [clear]]
  exact hc

theorem cusp_allOver (u : CuspSpace N r) (hu : ∀ n, cuspRows N r u n ∈ algs) :
    AllOver algs N (r+2) (u : ℍ → ℂ) := by
  apply (cusp_essential u).descend_positive le_rfl
  intro n
  rw [cusp_row]
  exact hu n

end Arithmetic
end MockCoefficients
