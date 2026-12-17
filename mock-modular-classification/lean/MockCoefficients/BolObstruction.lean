module

public import MockCoefficients.BolKernel
public import MockCoefficients.PeriodDescent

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

open scoped MatrixGroups

/-- A weakly holomorphic primitive of weight -r at a principal level. -/
def HasWeakPrimitive (r : ℕ) (H : ℍ → ℂ) :=
  ∃ (N : ℕ) (P : ℂ → ℂ), 0 < N ∧ (∀ u ∈ upper, DifferentiableAt ℂ P u) ∧
    (∀ γ ∈ CongruenceSubgroup.Gamma N, restrictH P ∣[-(r:ℤ)] γ = restrictH P) ∧
    Polar ⊤ (-(r:ℤ)) (restrictH P) ∧ restrictH (bol r P) = H

theorem Maass.holomorphic_part (h : Maass M r F G) (hz : restrictH G = 0)
    (u : ℂ) (hu : u ∈ upper) : DifferentiableAt ℂ F u := by
  have he : G u = 0 := congrFun hz ⟨u,hu⟩
  apply holo_of_db_zero ((h.smooth _ hu).differentiableAt (by simp))
  rw [db_shadow hu (h.shadow _ hu),he,map_zero,mul_zero,mul_zero]

theorem weak_maass {P : ℂ → ℂ} (hm : 0 < M)
    (hd : ∀ u ∈ upper, DifferentiableAt ℂ P u)
    (hi : ∀ γ ∈ CongruenceSubgroup.Gamma M, restrictH P ∣[-(r:ℤ)] γ = restrictH P)
    (hp : Polar ⊤ (-(r:ℤ)) (restrictH P)) : Maass M r P 0 := by
  have hh : DifferentiableOn ℂ P upper := fun u hu => (hd u hu).differentiableWithinAt
  have hs : WithShadow r P 0 := by
    refine ⟨fun u hu => (hh.analyticAt (upper_open.mem_nhds hu)).contDiffAt.restrict_scalars ℝ,
      fun _ _ => differentiableAt_const _,fun u hu => ?_⟩
    rw [xi_db,db_holo (hd u hu),map_zero,mul_zero]
    rfl
  refine ⟨hs,hm,hi,hp,fun γ => ?_⟩
  rw [← cuspShadow_eq]
  apply (hs.acted γ).decay (K := ⊤)
  rw [acted_eq]
  exact hp γ

theorem Maass.subtract_weak (h : Maass M r F G) {P : ℂ → ℂ}
    (hp : Maass M r P 0) : Maass M r (F-P) G := by
  have he : restrictH (F-P) = restrictH F - restrictH P := rfl
  refine ⟨⟨fun u hu => (h.smooth _ hu).sub (hp.smooth _ hu),h.holo,?_⟩,h.level,?_,?_,h.vanishes⟩
  · intro u hu
    have hh : db (F-P) u + db P u = db F u := by
      rw [db,← diff_add (F := F-P)
        (((h.smooth u hu).sub (hp.smooth u hu)).differentiableAt (by simp))
        ((hp.smooth u hu).differentiableAt (by simp)),sub_add_cancel]
    rw [db_holo (hp.holomorphic_part rfl u hu),add_zero] at hh
    rw [xi_db,hh,← xi_db,h.shadow _ hu]
  · intro γ hγ
    rw [he,SlashAction.sub_slash,h.invariant γ hγ,hp.invariant γ hγ]
  · intro γ
    rw [he,SlashAction.sub_slash,sub_eq_add_neg,← neg_one_smul ℂ (restrictH P ∣[-(r:ℤ)] γ)]
    exact .add (h.growth γ) (.smul (by trivial) (hp.growth γ))

theorem Maass.primitive_iff (h : Maass M r F G) :
    HasWeakPrimitive r (restrictH (bol r F)) ↔ restrictH G = 0 := by
  refine ⟨?_,fun hz => ⟨M,F,h.level,h.holomorphic_part hz,h.invariant,h.growth,rfl⟩⟩
  rintro ⟨N,P,hn,hd,hi,hp,he⟩
  have hf := Arithmetic.raise_level h hn
  have hg := Arithmetic.raise_level (weak_maass hn hd hi hp) h.level
  rw [mul_comm M N] at hg
  apply (hf.subtract_weak hg).kernel_shadow
  funext u
  have hx : bol r P u = bol r F u := congrFun he u
  change bol r (F-P) u = 0
  rw [bol,iter_sub (h.smooth _ u.im_pos) (hg.smooth _ u.im_pos),sub_div]
  exact sub_eq_zero.mpr hx.symm

end Jet
end MockCoefficients
