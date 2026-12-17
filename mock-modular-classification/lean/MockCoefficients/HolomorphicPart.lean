module

public import MockCoefficients.ShadowTail
public import MockCoefficients.ShadowSlash

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function

namespace Jet
open Complex Projection Filter Arcs
open UpperHalfPlane hiding I
open scoped ComplexConjugate Topology ContDiff Classical Matrix MatrixGroups Modular ModularForm

variable {F G U : ℂ → ℂ} {z : ℂ} {w : ℝ} {r d : ℕ}

/-- The local growth condition only asks for boundedness after clearing
a finite pole. The shadow itself tends to zero. -/
structure CuspData (w : ℝ) (d : ℕ) (F G : ℂ → ℂ) : Prop where
  width : 0 < w
  per : ∀ u ∈ upper, F (u+w) = F u
  bound : IsBoundedAtImInfty (clear w d (restrictH F))
  zero : IsZeroAtImInfty (restrictH G)

def shadowCoeff (w : ℝ) (G : ℂ → ℂ) (n : ℕ) :=
  (qExpansion w (restrictH G)).coeff n

def plus (w : ℝ) (r : ℕ) (F G : ℂ → ℂ) :=
  F - correction w r (shadowCoeff w G)

def coeff (w : ℝ) (d r : ℕ) (F G : ℂ → ℂ) :=
  entry w d (restrictH (plus w r F G))

theorem WithShadow.period (h : WithShadow r F G)
    (hp : ∀ u ∈ upper, F (u+w) = F u) (hz : z ∈ upper) : G (z+w) = G z := by
  have hi : (z+w).im = z.im := by simp
  have ht : z+w ∈ upper := by change 0 < (z+w).im; rw [hi]; exact hz
  have he : (fun u => F (u+w)) =ᶠ[𝓝 z] F :=
    (upper_open.eventually_mem hz).mono hp
  have hd := (shifted ((h.smooth _ ht).differentiableAt (by simp))).fderiv
  rw [← h.shadow _ ht,← h.shadow _ hz,xi,xi,hi,anti,anti,← hd,he.fderiv_eq]

theorem CuspData.series (c : CuspData w d F G) (h : WithShadow r F G) :
    QSeries w G (shadowCoeff w G) := by
  refine ⟨c.width,fun u hu => ?_⟩
  exact hasSum_qExpansion c.width (restrict_period (fun _ hz => h.period c.per hz))
    (restrict_holo h.holo) (ZeroAtFilter.boundedAtFilter c.zero) ⟨u,hu⟩

theorem CuspData.no_constant (c : CuspData w d F G) (h : WithShadow r F G) :
    shadowCoeff w G 0 = 0 :=
  tendsto_nhds_unique (tendsto_atImInfty_of_hasSum_qExpansion c.width (c.series h).atH) c.zero

theorem CuspData.tail (c : CuspData w d F G) (h : WithShadow r F G) :
    Tail w r (correction w r (shadowCoeff w G)) :=
  (c.series h).correction_tail _

theorem CuspData.holo (c : CuspData w d F G) (h : WithShadow r F G) (hz : z ∈ upper) :
    DifferentiableAt ℂ (plus w r F G) z := by
  have ht := (c.tail h).smooth _ hz
  have hf := h.smooth _ hz
  apply holo_of_db_zero ((hf.sub ht).differentiableAt (by simp))
  have he : db (plus w r F G) z + db (correction w r (shadowCoeff w G)) z = db F z := by
    rw [plus,db,← diff_add (F := F - correction w r (shadowCoeff w G))
      ((hf.sub ht).differentiableAt (by simp))
      (ht.differentiableAt (by simp)),sub_add_cancel]
  have hd : db F z = amp r * factor G r z := db_shadow hz (h.shadow _ hz)
  rw [(c.series h).correction_db (c.no_constant h) r hz,hd] at he
  exact add_right_cancel (he.trans (zero_add _).symm)

theorem clear_bound (hw : 0 < w) (d : ℕ) (hb : IsBoundedAtImInfty (restrictH U)) :
    IsBoundedAtImInfty (clear w d (restrictH U)) := by
  have hq : IsBoundedAtImInfty (fun u : ℍ => Periodic.qParam w u ^ d) :=
    ((qParam_tendsto_atImInfty hw).pow d).isBigO_one ℝ
  exact BoundedAtFilter.mul hq hb

theorem CuspData.expansion (c : CuspData w d F G) (h : WithShadow r F G) :
    Expansion w d (restrictH (plus w r F G)) := by
  let U := correction w r (shadowCoeff w G)
  have ht : Tail w r U := c.tail h
  let H := fun u => Periodic.qParam w u ^ d * (F - U) u
  refine ⟨c.width,restrict_period (F := H) (w := w) ?_,restrict_holo (F := H) ?_,?_⟩
  · intro u hu
    simp only [H,Pi.sub_apply,shift_param c.width,c.per u hu,ht.period u hu]
  · intro u hu
    exact (mode_deriv w d u).differentiableAt.mul (c.holo h hu)
  · have ht' := clear_bound c.width d (U := U) (ZeroAtFilter.boundedAtFilter ht.zero)
    have he : clear w d (restrictH (plus w r F G)) =
        clear w d (restrictH F) + -clear w d (restrictH U) := by
      funext u
      simp [clear,restrictH,plus,U,mul_add,sub_eq_add_neg]
    rw [he]
    exact BoundedAtFilter.add c.bound (BoundedAtFilter.neg ht')

theorem CuspData.fourier (c : CuspData w d F G) (h : WithShadow r F G) :
    FourierAt w d (plus w r F G) (coeff w d r F G) :=
  of_expansion (c.expansion h)

theorem CuspData.bol_eq (c : CuspData w d F G) (h : WithShadow r F G) (hz : z ∈ upper) :
    bol r F z = bol r (plus w r F G) z := by
  rw [plus,bol,bol,iter_sub (h.smooth _ hz) ((c.tail h).smooth _ hz),
    (c.tail h).kill _ hz _ (Nat.lt_succ_self r),sub_zero]

theorem CuspData.bol_series (c : CuspData w d F G) (h : WithShadow r F G) :
    FourierAt w d (bol r F) (fun n => (((n:ℂ)-d)/w)^(r+1) * coeff w d r F G n) := by
  refine ⟨c.width,fun u hu => ?_⟩
  rw [c.bol_eq h hu]
  exact ((c.fourier h).bol r).sum u hu

end Jet

end MockCoefficients
