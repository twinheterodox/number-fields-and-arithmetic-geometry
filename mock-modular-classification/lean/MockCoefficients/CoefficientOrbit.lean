module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import OAI.NumberTheory.Transcendence.Curves.Cover.Frame
public import OAI.NumberTheory.Transcendence.Fields.Automorphism

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Arithmetic
open OAI.NumberTheory.Transcendence Module
open scoped Classical

variable {I : Type} (K : IntermediateField ℚ ℂ) (a : I → ℂ)

def orbitSpace : Submodule ℂ (I → ℂ) :=
  Submodule.span ℂ (Set.range fun σ : ℂ ≃ₐ[K] ℂ => fun i => σ (a i))

theorem self_mem : a ∈ orbitSpace K a :=
  Submodule.subset_span ⟨AlgEquiv.refl, rfl⟩

/-- Finite generation of the additive group containing the coefficients
bounds the dimension of the orbit, even for an infinite index set. -/
theorem finite_orbit (h : ∃ L : Submodule ℤ ℂ, L.FG ∧ ∀ n, a n ∈ L) :
    FiniteDimensional ℂ (orbitSpace K a) := by
  obtain ⟨L,⟨s,hs⟩,ha⟩ := h
  have ht (i : I) : ∃ c : s → ℤ, ∑ j, c j • (j:ℂ) = a i := by
    apply (Submodule.mem_span_range_iff_exists_fun ℤ (v := fun j : s => (j:ℂ))).mp
    rw [show Set.range (fun j : s => (j:ℂ)) = (s:Set ℂ) by ext x; simp,hs]
    exact ha i
  choose c hc using ht
  let v (j : s) (i : I) : ℂ := c i j
  have hf : FiniteDimensional ℂ (Submodule.span ℂ (Set.range v)) :=
    Module.Finite.span_of_finite _ (Set.finite_range _)
  apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range v))
  apply Submodule.span_le.mpr
  rintro _ ⟨σ,rfl⟩
  refine (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨fun j => σ (j:ℂ),?_⟩
  funext i
  simp only [Finset.sum_apply,Pi.smul_apply,v,smul_eq_mul]
  rw [← hc i,map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul,zsmul_eq_mul,mul_comm]

theorem stable (σ : ℂ ≃ₐ[K] ℂ) {x : I → ℂ} (hx : x ∈ orbitSpace K a) :
    (fun i => σ (x i)) ∈ orbitSpace K a := by
  unfold orbitSpace at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨τ,rfl⟩ := hy
    exact Submodule.subset_span ⟨τ.trans σ,rfl⟩
  | zero =>
    simpa only [Pi.zero_apply,map_zero] using! (orbitSpace K a).zero_mem
  | add x y _ _ ih jh =>
    simp only [Pi.add_apply,map_add]
    exact (orbitSpace K a).add_mem ih jh
  | smul c y _ ih =>
    simp only [Pi.smul_apply,smul_eq_mul,map_mul]
    exact (orbitSpace K a).smul_mem (σ c) ih

/-- Pivot coordinates are values at actual indices. Every automorphism
fixing K preserves the normalized pivot matrix, hence fixes every row. -/
theorem fixed_basis [FiniteDimensional ℂ (orbitSpace K a)] :
    ∃ b : Basis (Fin (finrank ℂ (orbitSpace K a))) ℂ (orbitSpace K a),
      ∀ j i, (b j).val i ∈ K := by
  let ev (i : I) : Dual ℂ (orbitSpace K a) := (LinearMap.proj i).comp (orbitSpace K a).subtype
  have he (x : orbitSpace K a) (hx : ∀ i, ev i x = 0) : x = 0 :=
    Subtype.ext (funext hx)
  obtain ⟨b,p,hp⟩ := exists_basis_pivot ev he
  refine ⟨b,fun j i => (Fields.fixed_iff_mem K _).mp fun σ => ?_⟩
  let y : orbitSpace K a := ⟨_,stable K a σ (b j).property⟩
  have hy : y = b j := by
    apply b.repr.injective
    ext l
    rw [hp y]
    change σ (ev (p l) (b j)) = _
    rw [← hp]
    simp [Finsupp.single_apply]
  exact congrArg (fun x : orbitSpace K a => x.val i) hy

end Arithmetic
end MockCoefficients
