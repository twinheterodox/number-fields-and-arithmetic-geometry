module

public import Adelic.Middle

@[expose] public section
noncomputable section
namespace Adelic
open Signed IntermediateField
open scoped NumberField

variable {I : Type} [Fintype I] (x : I → Qbar)

abbrev fieldOf (x : I → Qbar) := IntermediateField.adjoin ℚ (Set.range x)

def fieldEntry (i : I) : fieldOf x := ⟨x i,subset_adjoin ℚ _ (Set.mem_range_self i)⟩

def Stable (x : I → Qbar) := ∀ σ : GQ, (listValues x).map σ = listValues x

variable {x} (h : Stable x)
include h

theorem reorder (σ : GQ) : ∃ e : Equiv.Perm I, ∀ i, x (e i) = σ (x i) := by
  apply relabel (fun i => σ (x i)) x
  simpa only [listValues,Multiset.map_map,Function.comp_def] using h σ

theorem normal_field : Normal ℚ (fieldOf x) := by
  apply normal_iff_forall_map_le'.mpr
  intro σ
  obtain ⟨e,he⟩ := reorder h σ
  apply IntermediateField.map_le_iff_le_comap.mpr
  apply adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  change σ (x i) ∈ fieldOf x
  rw [← he]
  exact (fieldEntry x (e i)).property

theorem degree_bound [FiniteDimensional ℚ (fieldOf x)] [IsGalois ℚ (fieldOf x)] :
    Module.finrank ℚ (fieldOf x) ≤ (Fintype.card I).factorial := by
  have ha (σ : Gal(fieldOf x/ℚ)) :
      ∃ e : Equiv.Perm I, ∀ i, fieldEntry x (e i) = σ (fieldEntry x i) := by
    obtain ⟨τ,rfl⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := fieldOf x) Qbar σ
    obtain ⟨e,he⟩ := reorder h τ
    refine ⟨e,fun i => Subtype.ext ?_⟩
    exact (he i).trans (τ.restrictNormal_commutes (fieldOf x) (fieldEntry x i)).symm
  choose e he using ha
  have hinj : Function.Injective e := by
    intro σ τ hστ
    apply AlgEquiv.coe_toAlgHom_injective
    apply adjoin_algHom_ext
    rintro _ ⟨i,rfl⟩
    change σ (fieldEntry x i) = τ (fieldEntry x i)
    rw [← he,← he,hστ]
  rw [← IsGalois.card_aut_eq_finrank,← Nat.card_eq_fintype_card,← Nat.card_perm]
  exact Nat.card_le_card_of_injective e hinj

omit h [Fintype I] in
def embedIntegers (E : IntermediateField ℚ Qbar) : 𝓞 E →+* 𝓞 Qbar where
  toFun a := ⟨algebraMap E Qbar (a:E),
    isIntegral_algebraMap_iff.mpr (show IsIntegral ℤ (a:E) from a.property)⟩
  map_zero' := by exact Subtype.ext rfl
  map_one' := by exact Subtype.ext rfl
  map_add' := by intros; exact Subtype.ext rfl
  map_mul' := by intros; exact Subtype.ext rfl

theorem makeSpectrum {q d M : ℕ} (hm : (Fintype.card I).factorial ≤ M)
    (hi : ∀ i, IsIntegral ℤ ((q:Qbar)^d * x i))
    (hw : ∀ i, ∀ e : Qbar →+* ℂ, ‖e (x i)‖ = 1) :
    ∃ u : Spectrum I q d M, ∃ j : 𝓞 u.E →+* 𝓞 Qbar,
      ∀ i, (j (u.a i) : Qbar) = (q:Qbar)^d * x i := by
  let E := fieldOf x
  have : Finite (Set.range x) := Set.finite_range x
  let : FiniteDimensional ℚ E :=
    finiteDimensional_adjoin fun a _ => Algebra.IsIntegral.isIntegral a
  let : NumberField E := {}
  let : Normal ℚ E := normal_field h
  let : IsGalois ℚ E := {}
  let a (i : I) : 𝓞 E := ⟨(q:E)^d * fieldEntry x i,by
    apply (isIntegral_algebraMap_iff (R := ℤ) (B := Qbar)).mp
    rw [map_mul,map_pow,map_natCast]
    exact hi i⟩
  let e : Qbar →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := Qbar) (M := ℂ)).toRingHom
  let j := e.comp (algebraMap E Qbar)
  have ha (i : I) : algebraMap E Qbar (a i : E) = (q:Qbar)^d * x i := by
    change algebraMap E Qbar ((q:E)^d * fieldEntry x i) = _
    rw [map_mul,map_pow,map_natCast]
    rfl
  have hp (i : I) (σ : Gal(E/ℚ)) : ‖j (σ (a i))‖ = (q:ℝ)^d := by
    obtain ⟨τ,rfl⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := E) Qbar σ
    change ‖e (algebraMap E Qbar (τ.restrictNormal E (a i)))‖ = _
    rw [τ.restrictNormal_commutes,ha,map_mul,map_pow,map_natCast,map_mul,map_pow,
      map_natCast,norm_mul,norm_pow,Complex.norm_natCast]
    rw [show ‖e (τ (x i))‖ = 1 from hw i (e.comp τ.toRingEquiv.toRingHom),mul_one]
  exact ⟨⟨E,(degree_bound h).trans hm,j,a,hp⟩,embedIntegers E,ha⟩

end Adelic
