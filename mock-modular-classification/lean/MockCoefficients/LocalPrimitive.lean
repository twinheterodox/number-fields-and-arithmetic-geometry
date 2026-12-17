module

public import MockCoefficients.SplitClass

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

variable {t : ℝ} {a b : ℕ → ℂ} {H U : ℂ → ℂ}

/-- A cuspidal series has periodic, cuspidal primitives of every order. -/
theorem QSeries.iter_primitive (h : QSeries t H a) (ha : a 0 = 0) (j : ℕ) :
    ∃ (P : ℂ → ℂ) (c : ℕ → ℂ), QSeries t P c ∧ c 0 = 0 ∧
      ∀ u ∈ upper, dz^[j] P u = H u := by
  induction j with
  | zero => exact ⟨H,a,h,ha,fun _ _ => rfl⟩
  | succ j ih =>
    obtain ⟨P,c,hp,hc,he⟩ := ih
    refine ⟨_,_,hp.primitive,integral_zero _ _,fun u hu => ?_⟩
    have hn : dz (Jet.primitive t c) =ᶠ[𝓝 u] P := by
      filter_upwards [upper_open.eventually_mem hu] with v hv
      have hd := hp.primitive_deriv hc hv
      exact (dz_holo hd.differentiableAt).trans hd.deriv
    rw [iterate_succ_apply,(iter_congr hn j).eq_of_nhds,he u hu]

theorem QSeries.bol_primitive (h : QSeries t H a) (ha : a 0 = 0) (r : ℕ) :
    ∃ (P : ℂ → ℂ) (c : ℕ → ℂ), QSeries t P c ∧ c 0 = 0 ∧
      ∀ u ∈ upper, bol r P u = H u := by
  obtain ⟨P,c,hp,hc,he⟩ := h.iter_primitive ha (r+1)
  let s := scale^(r+1)
  refine ⟨fun u => s * P u,fun n => s * c n,⟨h.pos,?_⟩,by simp [hc],fun u hu => ?_⟩
  · intro u hu
    simpa only [mul_assoc] using (hp.sum u hu).mul_left s
  · rw [bol,iter_scale (hp.smooth hu),he u hu]
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ scale_ne)

theorem shadow_of_db (hz : z ∈ upper) (he : db F z = amp r * factor G r z) :
    xi r F z = G z := by
  have hh := db_shadow (r := r) (F := F) (G := xi r F) (z := z) hz rfl
  have hn : delta z ≠ 0 := by
    rw [delta_eq]
    exact mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero)
      (by exact_mod_cast (show 0 < z.im from hz).ne')
  exact (starRingEnd ℂ).injective (mul_left_cancel₀ (pow_ne_zero _ hn)
    (mul_left_cancel₀ (amp_ne r) (hh.symm.trans he)))

/-- A bounded primitive for the sum of the two cusp differentials at
one cusp. The two sets of Fourier coefficients may be unrelated. -/
theorem local_solution (hh : QSeries t H a) (ha : a 0 = 0)
    (hg : QSeries t G b) (hb : b 0 = 0) (r : ℕ) :
    ∃ (P : ℂ → ℂ) (c : ℕ → ℂ), QSeries t P c ∧ c 0 = 0 ∧
      WithShadow r (P + correction t r b) G ∧
      ∀ u ∈ upper, bol r (P + correction t r b) u = H u := by
  obtain ⟨P,c,hp,hc,he⟩ := hh.bol_primitive ha r
  have ht := hg.correction_tail r
  refine ⟨P,c,hp,hc,⟨fun u hu => (hp.smooth hu).add (ht.smooth _ hu),
    fun _ hu => hg.holo hu,fun u hu => ?_⟩,fun u hu => ?_⟩
  · apply shadow_of_db hu (G := G)
    rw [db,diff_add ((hp.smooth hu).differentiableAt (by simp))
      ((ht.smooth u hu).differentiableAt (by simp)),show diff I P u = 0 from db_holo (hp.holo hu),
      zero_add]
    exact hg.correction_db hb r hu
  · rw [bol,iter_add (hp.smooth hu) (ht.smooth u hu),
      ht.kill _ hu _ (Nat.lt_succ_self r),add_zero]
    exact he u hu

end Jet
end MockCoefficients
