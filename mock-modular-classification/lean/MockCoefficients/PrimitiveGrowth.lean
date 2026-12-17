module

public import MockCoefficients.LaurentPrimitive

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
variable {r : ℕ} {H P : ℂ → ℂ}

theorem clear_weak (hf : Weak N k f) :
    ∃ d, ∀ j ≥ d, Expansion N j f := by
  obtain ⟨d,hd⟩ := exists_crop hf.expands
  exact ⟨d,fun j hj => from_crop hf.period hf.holo (hd j hj)⟩

theorem zero_residue_solution (hf : Weak N ((r+2:ℕ):ℤ) (restrictH H))
    (hz : rows N (restrictH H) 0 = 0) :
    ∃ (P : ℂ → ℂ) (d : ℕ), Expansion N d (restrictH P) ∧
      (∀ u ∈ upper, P (u+(N:ℝ)) = P u) ∧ Solution r P H 0 := by
  obtain ⟨d,hd⟩ := clear_weak hf
  have he := hd d le_rfl
  have h0 : entry N d (restrictH H) d = 0 := by rw [entry_rows he,sub_self,hz]
  obtain ⟨P,hp,hs⟩ := (of_expansion he).inverse_bol h0 r
  exact ⟨P,d,hp.expansion,fun _ hu => hp.periodic hu,hs⟩

theorem zero_shadow_holo (hs : WithShadow r P 0) (u : ℂ) (hu : u ∈ upper) :
    DifferentiableAt ℂ P u := by
  apply holo_of_db_zero ((hs.smooth _ hu).differentiableAt (by simp))
  rw [db_shadow hu (hs.shadow _ hu)]
  simp

theorem zero_residue_expands (hf : Weak N ((r+2:ℕ):ℤ) (restrictH H))
    (hz : rows N (restrictH H) 0 = 0) (hs : Solution r P H 0)
    (hp : ∀ u ∈ upper, P (u+(N:ℝ)) = P u) : Expands N (restrictH P) := by
  obtain ⟨U,d,he,hu,ht⟩ := zero_residue_solution hf hz
  obtain ⟨c,hc⟩ := ht.period_unique he.width hs hu hp
  have hd : restrictH P = restrictH U + (fun _ : ℍ => c) :=
    funext fun u => hc u u.im_pos
  have hb := clear_bound (U := fun _ => c) he.width d (Filter.const_boundedAtFilter _ c)
  have hx : IsBoundedAtImInfty (clear N d (restrictH P)) := by
    rw [hd,show clear N d (restrictH U + (fun _ => c)) =
      clear N d (restrictH U) + clear N d (restrictH (fun _ => c)) by
        funext z; simp [clear,restrictH,mul_add]]
    exact Filter.BoundedAtFilter.add he.bdd hb
  exact expands_of_clear (from_crop (restrict_period hp)
    (restrict_holo (zero_shadow_holo hs.toWithShadow)) hx)

theorem weak_primitive (hf : Essential N ((r+2:ℕ):ℤ) (restrictH H))
    (hs : Solution r P H 0)
    (hi : Modular.InvAt (-(r:ℤ)) (Gamma1 N) (restrictH P)) :
    Weak N (-(r:ℤ)) (restrictH P) := by
  have ht := hi.mono (Modular.gamma_le_gamma1 N)
  refine ⟨ht,restrict_holo (zero_shadow_holo hs.toWithShadow),fun γ => ?_⟩
  have ha := hs.slash γ
  rw [show cuspShadow γ r 0 = 0 by funext u; simp [cuspShadow]] at ha
  rw [← acted_eq]
  apply zero_residue_expands _ _ ha (principal_period ht γ)
  · rw [cuspShadow_eq]
    exact hf.weak.slash γ
  · rw [cuspShadow_eq]
    exact hf.constant γ

end Arithmetic
end MockCoefficients
