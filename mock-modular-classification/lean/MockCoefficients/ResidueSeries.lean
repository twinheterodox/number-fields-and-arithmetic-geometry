module

public import MockCoefficients.ResidueForm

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

theorem project_clear {s : ℝ} (hs : 0 < s) (hq : 0 < q) (d a : ℕ) (F : ℂ → ℂ) (u : ℂ) :
    project s q (a+d) (fun v => Periodic.qParam s v ^ d * F v) u =
      Periodic.qParam s u ^ d * project s q a F u := by
  simp only [project,average,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [moved hs,mul_pow,phase,phase,add_mul,pow_add,mul_comm d j,pow_mul]
  have hn := Projection.ne hq
  field_simp
  rw [pow_mul]
  ring

theorem FourierAt.projected {s : ℝ} {b : ℕ → ℂ} (h : FourierAt s d F b)
    (hq : 0 < q) (a : ℕ) :
    FourierAt s d (project s q a F) (fun n => if n ≡ a+d [MOD q] then b n else 0) := by
  unfold FourierAt at h
  refine ⟨h.pos,fun u hu => ?_⟩
  have ht := project_series h.pos hq (a+d) h.sum hu
  rw [project_clear h.pos hq] at ht
  exact ht.congr_fun fun n => by split <;> simp

theorem projected_series (h : WithShadow r F G) (c : CuspData w d F G)
    (hq : 0 < q) (a : ℕ) :
    FourierAt w d (bol r (project w q a F))
      (fun n => if n ≡ a+d [MOD q] then (((n:ℂ)-d)/w)^(r+1) * coeff w d r F G n else 0) := by
  refine ⟨c.width,fun u hu => ?_⟩
  rw [projected_bol h _ _ _ hu]
  simpa only [ofReal_natCast] using ((c.bol_series h).projected hq a).sum u hu

theorem reverse_series (h : WithShadow r F G) (c : CuspData w d F G)
    (hq : 0 < q) (a : ℕ) :
    QSeries w (projectedShadow w q a G)
      (fun n => if n+a ≡ 0 [MOD q] then shadowCoeff w G n else 0) := by
  have hs := c.series h
  refine ⟨c.width,fun u hu => ?_⟩
  rw [← (h.projected w q a).shadow u hu]
  have hh : ∀ v : ℂ, 0 < v.im → HasSum (fun n => shadowCoeff w G n *
      Periodic.qParam w v ^ n) (xi r F v) := by
    intro v hv
    rw [h.shadow v hv]
    exact hs.sum v hv
  exact (shadow_series c.width hq a r (fun v hv =>
    (h.smooth v hv).differentiableAt (by simp)) hh hu).congr_fun fun n => by split <;> simp

theorem project_period (c : CuspData w d F G) (q a : ℕ) (hz : z ∈ upper) :
    project w q a F (z+(w:ℝ)) = project w q a F z := by
  apply congrArg (average q a)
  funext j
  rw [add_right_comm,c.per _ (shift_upper hz _)]

theorem reverse_zero (h : WithShadow r F G) (c : CuspData w d F G)
    (hq : 0 < q) (a : ℕ) :
    restrictH (projectedShadow w q a G) = 0 ↔
      ∀ n, n+a ≡ 0 [MOD q] → shadowCoeff w G n = 0 := by
  have hs := reverse_series h c hq a
  constructor
  · intro hz n hn
    have hf : FourierAt w 0 (projectedShadow w q a G)
        (fun m => if m+a ≡ 0 [MOD q] then shadowCoeff w G m else 0) := by
      simpa only [FourierAt,pow_zero,one_mul] using hs
    have he := hf.coeff n
    rw [hz,ite_eq_left hn] at he
    rw [entry,show clear w 0 0 = 0 by funext u; simp [clear],qExpansion_zero,map_zero] at he
    exact he.symm
  · intro hz
    funext u
    have he := hs.sum u u.im_pos
    have h0 (n : ℕ) : (if n+a ≡ 0 [MOD q] then shadowCoeff w G n else 0) = 0 := by
      split
      · exact hz n ‹_›
      · rfl
    simp only [h0,zero_mul] at he
    exact he.unique hasSum_zero

end Jet
end MockCoefficients
