module

public import MockCoefficients.SelectedPlane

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
open scoped ComplexConjugate Matrix
variable {r : ℕ} {u v : CuspSpace N r} {x y a b : ℂ}

theorem pair_zero (hu : u ≠ 0) (hv : v ≠ 0)
    (he : a • positiveClass N r u + b • negativeClass N r v = 0) :
    a = 0 ∧ b = 0 := by
  have h : positiveClass N r (a • u) + negativeClass N r (conj b • v) = 0 := by
    rw [map_smul,map_smulₛₗ,starRingEnd_self_apply,he]
  obtain ⟨h₁,h₂⟩ := cusp_direct h
  exact ⟨(smul_eq_zero.mp h₁).resolve_right hu,
    (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp ((smul_eq_zero.mp h₂).resolve_right hv)⟩

theorem single_descend (hu : u ≠ 0) (ha : ∀ n, rows N u n ∈ algs)
    (hf : Essential N ((r+2:ℕ):ℤ) f) (hal : ∀ n, rows N f n ∈ algs)
    (he : classAt (Gamma1 N) r f + x • positiveClass N r u = 0) :
    x ∈ algs := by
  let U : Unit → ℍ → ℂ := fun _ => u
  have hi : LinearIndependent ℂ (fun i => classAt (Gamma1 N) r (U i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have h : c () • positiveClass N r u = 0 := by simpa [U,positiveClass,cuspFun] using hc
    have h' : positiveClass N r (c () • u) + negativeClass N r 0 = 0 := by
      rw [map_smul,h,map_zero,add_zero]
    exact (smul_eq_zero.mp (cusp_direct h').1).resolve_right hu
  have h : classAt (Gamma1 N) r f = ∑ i, (-x) • classAt (Gamma1 N) r (U i) := by
    rw [Fintype.sum_unique,_root_.neg_smul x (classAt (Gamma1 N) r (U default))]
    exact eq_neg_of_add_eq_zero_left he
  exact neg_mem_iff.mp (hf.descend_class (v := U) (fun _ => cusp_essential u) hal
    (fun _ => ha) hi (a := fun _ => -x) h ())

/-- Compare two algebraic representatives over the same holomorphic
line and the same antiholomorphic line. Vanishing of the second projection
is allowed and forces both slopes to be algebraic. -/
theorem affine_descend (hu : u ≠ 0) (ha : ∀ n, rows N u n ∈ algs)
    (hf : Essential N ((r+2:ℕ):ℤ) f) (hg : Essential N ((r+2:ℕ):ℤ) g)
    (hf' : ∀ n, rows N f n ∈ algs) (hg' : ∀ n, rows N g n ∈ algs)
    (ha' : a ≠ 0) (hb' : b ≠ 0)
    (he : classAt (Gamma1 N) r f + x • positiveClass N r u = a • negativeClass N r v)
    (he' : classAt (Gamma1 N) r g + y • positiveClass N r u = b • negativeClass N r v) :
    ∃ A B : ℂ, A ∈ algs ∧ B ∈ algs ∧ B ≠ 0 ∧ x = A + B*y := by
  by_cases hv : v = 0
  · rw [hv,map_zero,smul_zero] at he he'
    exact ⟨x-y,1,sub_mem (single_descend hu ha hf hf' he) (single_descend hu ha hg hg' he'),
      one_mem _,one_ne_zero,by ring⟩
  let U : Fin 2 → ℍ → ℂ := ![u,g]
  have hi : LinearIndependent ℂ (fun i => classAt (Gamma1 N) r (U i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    rw [Fin.sum_univ_two] at hc
    change c 0 • positiveClass N r u + c 1 • classAt (Gamma1 N) r g = 0 at hc
    rw [eq_sub_of_add_eq he',smul_sub,← mul_smul,← mul_smul] at hc
    have heq : (c 0 - c 1*y) • positiveClass N r u + (c 1*b) • negativeClass N r v = 0 := by
      rw [sub_smul,← hc]
      abel
    obtain ⟨h₀,h₁⟩ := pair_zero hu hv heq
    have hc₁ := (mul_eq_zero.mp h₁).resolve_right hb'
    rw [hc₁,zero_mul,sub_zero] at h₀
    fin_cases i
    · exact h₀
    exact hc₁
  let B := a/b
  let c : Fin 2 → ℂ := ![B*y-x,B]
  have h : classAt (Gamma1 N) r f = ∑ i, c i • classAt (Gamma1 N) r (U i) := by
    rw [Fin.sum_univ_two]
    change _ = (B*y-x) • positiveClass N r u + B • classAt (Gamma1 N) r g
    rw [eq_sub_of_add_eq he,eq_sub_of_add_eq he',smul_sub,← mul_smul,← mul_smul,
      show B*b = a from div_mul_cancel₀ a hb',sub_smul]
    abel
  have hd := hf.descend_class (v := U) (by
    intro i
    fin_cases i
    · exact cusp_essential u
    exact hg) hf' (by
    intro i
    fin_cases i
    · exact ha
    exact hg') hi h
  exact ⟨-(B*y-x),B,neg_mem (hd 0),hd 1,div_ne_zero ha' hb',by ring⟩
end Arithmetic
end MockCoefficients
