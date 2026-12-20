module

public import PeriodDimension.Slicing

@[expose] public section
noncomputable section
namespace PeriodDimension
open Submodule Real

theorem strata.bound {m d : ℕ} {Y : MatEnd m} (h : strata Y d) :
    bounded d Y := by
  refine top_unique ?_
  rw [← show _ = ⊤ from h]
  apply span_mono
  rintro v ⟨r,a,j,h1,h2,hv⟩
  exact ⟨j+a,by omega,hv⟩

theorem pi_minimum {P : ℕ → Set ℂ} (hc : cylinders) (R : Resolution P) (ht : tateData P)
    (n : ℕ) (_hn : 1 ≤ n) : minimum n ((π:ℂ)^n) := by
  refine ⟨pi_compact n,?_⟩
  intro d hd hv
  have hs : systems (fun i : P d => i.val) d n := by
    intro s
    obtain ⟨G,i,m,σ,χ,L,Y,ho,hj,hb⟩ := ht d n s
    exact ⟨G,i,m,σ,χ,L,Y,ho,hj,hb.bound⟩
  apply pi_obstruction _ d n hd hs
  rw [Subtype.range_coe]
  exact volume_span hc R d hv

end PeriodDimension
