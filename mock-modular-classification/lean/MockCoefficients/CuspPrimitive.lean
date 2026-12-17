module

public import MockCoefficients.CuspSeries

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

open CongruenceSubgroup
variable {H : ℂ → ℂ}

def Principal (M r : ℕ) (F : ℂ → ℂ) :=
  ∀ γ ∈ CongruenceSubgroup.Gamma M, restrictH F ∣[-(r:ℤ)] γ = restrictH F

theorem Solution.cusp_expansion (hs : Solution r F H G)
    (hi : Principal M r F) (hh : CuspSeries M r H) (hg : CuspSeries M r G) (γ : Change) :
    ∃ (a b : ℕ → ℂ) (P : ℂ → ℂ) (c : ℂ),
      QSeries M P a ∧ a 0 = 0 ∧ QSeries M (cuspShadow γ r G) b ∧ b 0 = 0 ∧
      ∀ u ∈ upper, acted γ r F u = P u + correction M r b u + c := by
  obtain ⟨a,ha,h0⟩ := hh γ
  obtain ⟨b,hb,h1⟩ := hg γ
  obtain ⟨P,d,hp,hd,hf,he⟩ := local_solution ha h0 hb h1 r
  have hm : Solution r (P + correction M r b) (cuspShadow γ r H) (cuspShadow γ r G) :=
    ⟨hf,he⟩
  have ht (u) (hu : u ∈ upper) : (P + correction M r b) (u+(M:ℝ)) =
      (P + correction M r b) u := by
    rw [Pi.add_apply,Pi.add_apply,hp.period hu,(hb.correction_tail r).period u hu]
  obtain ⟨c,hc⟩ := hm.period_unique ha.pos (hs.slash γ) ht (principal_period hi γ)
  exact ⟨d,b,P,c,hp,hd,hb,h1,hc⟩

theorem Solution.cusp_limit (hs : Solution r F H G)
    (hi : Principal M r F) (hh : CuspSeries M r H) (hg : CuspSeries M r G) (γ : Change) :
    ∃ c, Tendsto (restrictH F ∣[-(r:ℤ)] γ) atImInfty (𝓝 c) := by
  obtain ⟨a,b,P,c,hp,ha,hb,_,he⟩ := hs.cusp_expansion hi hh hg γ
  have ht := tendsto_atImInfty_of_hasSum_qExpansion hp.pos hp.atH
  rw [ha] at ht
  have hl := (ht.add (hb.correction_tail r).zero).add (tendsto_const_nhds (x := c))
  rw [zero_add,zero_add] at hl
  rw [← acted_eq]
  exact ⟨c,hl.congr' (Eventually.of_forall (fun (u : ℍ) => (he u u.im_pos).symm))⟩

theorem Solution.bounded (hs : Solution r F H G)
    (hi : Principal M r F) (hh : CuspSeries M r H) (hg : CuspSeries M r G) (γ : Change) :
    IsBoundedAtImInfty (restrictH F ∣[-(r:ℤ)] γ) := by
  obtain ⟨_,hc⟩ := hs.cusp_limit hi hh hg γ
  exact hc.isBigO_one ℝ

theorem Solution.maass (hs : Solution r F H G)
    (hi : Principal M r F) (hh : CuspSeries M r H) (hg : CuspSeries M r G) :
    Maass M r F G := by
  obtain ⟨_,ha,_⟩ := hh.one
  exact ⟨hs.toWithShadow,by exact_mod_cast ha.pos,hi,
    fun γ => .bounded (hs.bounded hi hh hg γ),hg.vanishes⟩

/-- Diagonal recovery requires no growth hypothesis on a primitive. -/
theorem solution_of_exact {Γ : Subgroup Change} (hh : CuspSeries M r H)
    (hg : CuspSeries M r G) (hle : CongruenceSubgroup.Gamma M ≤ Γ)
    (he : bolForm r H + antiForm r G ∈ exactForms Γ r) :
    ∃ F, Solution r F H G ∧ Principal M r F := by
  obtain ⟨S,hs,ht⟩ := he
  obtain ⟨a,ha,h0⟩ := hh.one
  obtain ⟨b,hb,h1⟩ := hg.one
  obtain ⟨P,d,_,_,hf,hp⟩ := local_solution ha h0 hb h1 r
  have hl : Solution r (P + correction M r b) H G := ⟨hf,hp⟩
  obtain ⟨p,hd,hu⟩ := hl.diagonal hs.poly hs.diff ht
  exact ⟨fun u => S u u,hl.polynomial hd hu,fun γ hγ => hs.diagonal γ (hle hγ)⟩

end Jet
end MockCoefficients
