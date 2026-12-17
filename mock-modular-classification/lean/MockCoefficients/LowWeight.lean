module

public import MockCoefficients.PeriodDescent
public import Mathlib.NumberTheory.ModularForms.NormTrace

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


open Coordinates
variable {K : IntermediateField ℚ ℂ}

theorem negative_rows (hf : Weak N k f) (hp : Over K f)
    (i : ℤ) (hi : i < 0) : rows N f i ∈ K := by
  obtain ⟨d,hd⟩ := exists_crop hf.expands
  let b := d + i.natAbs
  let n := (i+b).toNat
  have hb : d ≤ b := Nat.le_add_right _ _
  have hi' : (n:ℤ) - b = i := by unfold n b; omega
  have hn : n < b := by omega
  have he := from_crop hf.period hf.holo (hd b hb)
  have he' : Expansion (↑(N:ℚ)) b f := by simpa using he
  have hh := (over_expansion he').mp hp n hn
  rw [← hi',← entry_rows he]
  simpa using hh

theorem conjugate_bounded (hf : Weak N k f) (hp : Polar algs k f)
    {σ : ℂ ≃ₐ[algs] ℂ} (h : Conjugates N σ.toRingEquiv k f g) :
    Bounded k (g-f) := by
  intro γ
  rw [SlashAction.sub_slash,((h.right.slash γ).has.sub (hf.slash γ).has).bounded_iff,
    HahnSeries.le_orderTop_iff_forall]
  intro i hi
  have hn : i < 0 := by exact_mod_cast hi
  rw [HahnSeries.coeff_sub,sub_eq_zero]
  exact (conjugate_row (σ := σ) h γ i).symm.trans
    ((Fields.fixed_iff_mem algs _).mpr (negative_rows (hf.slash γ) (hp γ) i hn) σ)

theorem low_constant (hf : Weak N k f) (hk : k ≤ 0) (hb : Bounded k f) :
    ∃ a : ℂ, f = Function.const ℍ a := by
  rcases hk.eq_or_lt with rfl|hk
  · exact ModularForm.eq_const_of_weight_zero (bundle hf.fixed hf.holo hb)
  · have he := ModularForm.isZero_of_neg_weight hk (bundle hf.fixed hf.holo hb)
    exact ⟨0,funext fun z => congrArg (fun F : ModularForm (CongruenceSubgroup.Gamma N) k =>
      F z) he⟩

theorem constant_row (N : ℕ) [NeZero N] (c : ℂ) (i : ℤ) (hi : i ≠ 0) :
    rows N (Function.const ℍ c) i = 0 := by
  have he : Function.const ℍ c = c • (1 : ℍ → ℂ) := by funext u; simp
  rw [he,rows,(HasExpansion.one.smul c).eq,HahnSeries.coeff_smul]
  simp [HahnSeries.coeff_one,hi]

theorem low_algebraic (hf : Weak N k f) (hk : k ≤ 0) (hp : Polar algs k f)
    (i : ℤ) (hi : i ≠ 0) : rows N f i ∈ algs := by
  apply (Fields.fixed_iff_mem algs _).mp
  intro σ
  obtain ⟨g,hg⟩ := hf.exists_conjugate σ.toRingEquiv
  obtain ⟨c,hc⟩ := low_constant (hg.right.sub hf) hk (conjugate_bounded hf hp (σ := σ) hg)
  have he := constant_row N c i hi
  rw [← hc,rows,(hg.right.has.sub hf.has).eq,HahnSeries.coeff_sub,sub_eq_zero,
    ← hg.infinity,auto_coeff] at he
  exact he

end Arithmetic
end MockCoefficients
