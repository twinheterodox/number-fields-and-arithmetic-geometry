module

public import MockCoefficients.ShadowEliminate

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Eigenforms
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
open Finset Filter UpperHalfPlane
open scoped Classical ComplexConjugate ModularForm Modular
variable {r M N : ℕ}

open Arithmetic Jet Coordinates Arcs
variable {p d : ℕ} {s t : Weight.Newform r} {f g : ℍ → ℂ} {u : ℕ → ℂ}

variable {F G : ℂ → ℂ} {a : ℂ} {S : Finset (Weight.Newform r)}

theorem oldFamily_constant (hr : 0 < r) (hS : ∀ s ∈ S, CM s)
    (h : Maass M r F G) (hg : restrictH G ∈ oldFamily S)
    (hp : Polar algs (-(r:ℤ)) (restrictH F)) (ha : LimitPart (restrictH F) a) :
    a ∈ algs := by
  induction S using Finset.induction_on generalizing M F G a with
  | empty =>
    let : NeZero M := ⟨h.level.ne'⟩
    exact negative_constant (zero_weak h (oldFamily_empty hg)) (by omega) hp ha
  | @insert s S _ ih =>
    obtain ⟨b,hb⟩ := eventually_atTop.mp (reduceAt_span hg)
    obtain ⟨p,hle,hq,hc,hz⟩ := (hS s (mem_insert_self ..)).trace_zero b
    let : NeZero p := ⟨hq.ne_zero⟩
    have ht := traceFactor_alg s hc
    have he : restrictH (traceShadow p r (traceFactor s p) G) ∈ oldFamily S := by
      rw [reduceAt_shadow s hq.pos]
      exact hb p hle.le hq hz
    have hm := ih (fun t h' => hS t (mem_insert_of_mem h'))
      (remove_maass h hq.pos (traceFactor s p)) he
      (remove_polar hq.pos ht le_rfl hp) (ha.remove hq.pos _)
    have hv := algs.mul_mem (algs.inv_mem (algs.add_mem (algs.one_mem) ht)) hm
    rwa [inv_mul_cancel_left₀ (traceFactor_ne s hq hc)] at hv

variable [NeZero N]

def activeForms (g : CuspSpace N r) : Finset (Weight.Newform r) :=
  ((eigenBasis N r).repr g).support.image Copy.f

theorem activeCM_iff (g : CuspSpace N r) :
    (∀ s ∈ activeForms g, CM s) ↔ ∀ i, (eigenBasis N r).repr g i ≠ 0 → CM i.f := by
  simp [activeForms]

theorem active_expand (g : CuspSpace N r) : (g : ℍ → ℂ) ∈ oldFamily (activeForms g) := by
  let := Fintype.ofFinite (Copy r N)
  have he := congrArg (cuspFun N r) ((eigenBasis N r).sum_repr g)
  rw [map_sum] at he
  change cuspFun N r g ∈ _
  rw [← he]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  by_cases hi : (eigenBasis N r).repr g i = 0
  · rw [hi,zero_smul]
    exact Submodule.zero_mem _
  apply Submodule.smul_mem
  have hf : i.f ∈ activeForms g := Finset.mem_image.mpr ⟨i,Finsupp.mem_support_iff.mpr hi,rfl⟩
  have hB : cuspFun N r (eigenBasis N r i) = oldAt i.d i.f :=
    (eigenBasis_apply i).trans (funext i.eval)
  rw [hB]
  exact oldFamily_mem hf i.pos

omit [NeZero N] in
/-- For positive r algebraic polar parts and CM of each actual active
primitive constituent suffice for algebraicity of the constant. -/
theorem cm_constant {m w : ℕ} [NeZero (m^2)] (hr : 0 < r) (h : Maass M r F G)
    (c : CuspData w d F G) (hm : M ∣ m) (hp : Polar algs (-(r:ℤ)) (restrictH F))
    (g : CuspSpace (m^2) r) (hg : (g : ℍ → ℂ) = restrictH (newShadow m r G))
    (hc : ∀ i, (eigenBasis (m^2) r).repr g i ≠ 0 → CM i.f) :
    positivePart w d r F G 0 ∈ algs := by
  have hpos : 0 < m := Nat.pos_of_ne_zero fun he =>
    NeZero.ne (m^2) (by simp [he])
  have hh : Maass m r F G := by
    obtain ⟨j,hj⟩ := hm
    rw [hj,mul_comm]
    exact raise_level h (Nat.pos_of_mul_pos_left (hj ▸ hpos))
  have he := active_expand g
  rw [hg] at he
  apply oldFamily_constant hr ((activeCM_iff g).mpr hc) (dilate_maass hh) he
  · rw [dilate_move hpos]
    exact hp.change le_rfl _ _
  rw [dilate_move hpos]
  exact (limit_part c h.toWithShadow).move_of _ _

end Eigenforms
end MockCoefficients
