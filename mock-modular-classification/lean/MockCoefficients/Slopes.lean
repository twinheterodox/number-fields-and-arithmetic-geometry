module

public import MockCoefficients.Orbit

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


open IntermediateField
variable {σ ι τ : Type} {K : IntermediateField ℚ ℂ}
  {S : Set (σ → ℂ)} {x : σ → ℂ}

/-- Fixed entries and all rational expressions in them may be used as coefficients. -/
theorem Ratio.fixed_field {e : τ → (σ → ℂ) → ℂ} (he : ∀ i, Ratio K S (e i))
    (hfix : ∀ y ∈ S, ∀ i, e i y = e i x) (c : generated K (fun i => e i x)) :
    Ratio K S (fun _ => (c : ℂ)) := by
  have hm : (c : ℂ) ∈ IntermediateField.adjoin K (Set.range (fun i => e i x)) := by
    change (c : ℂ) ∈ (IntermediateField.adjoin K (Set.range (fun i => e i x))).restrictScalars ℚ
    rw [restrictScalars_adjoin_eq_sup]
    exact c.property
  refine Ratio.adjoin ?_ _ hm
  rintro _ ⟨i,rfl⟩
  exact (he i).congr fun y hy => hfix y hy i

abbrev Plane := ℂ × ℂ

def wedge (u v : Plane) : ℂ := u.1 * v.2 - u.2 * v.1

/-- Ratio for the unique multiple of the first column that puts the
second column in the fixed antiholomorphic direction. -/
def slope (w p d : Plane) : ℂ := -wedge p d / wedge w d

theorem slope_eq {w p d : Plane} {β c : ℂ} (h : wedge w d ≠ 0)
    (he : p + β • w = c • d) : slope w p d = β := by
  rw [slope, div_eq_iff h]
  have hp := eq_sub_of_add_eq he
  rw [hp]
  simp only [wedge, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem slope_shift (w p d : Plane) (t : ℂ) (h : wedge w d ≠ 0) :
    slope w (p + t • w) d = slope w p d - t := by
  unfold slope
  rw [div_sub' h, div_left_inj₀ h]
  simp only [wedge, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

def RationalPlane (K : IntermediateField ℚ ℂ) (S : Set (σ → ℂ))
    (w : (σ → ℂ) → Plane) : Prop :=
  Ratio K S (fun y => (w y).1) ∧ Ratio K S (fun y => (w y).2)

theorem RationalPlane.wedge {w d : (σ → ℂ) → Plane}
    (hw : RationalPlane K S w) (hd : RationalPlane K S d) :
    Ratio K S (fun y => MockCoefficients.wedge (w y) (d y)) :=
  (hw.1.mul hd.2).sub (hw.2.mul hd.1)

theorem RationalPlane.slope {w p d : (σ → ℂ) → Plane}
    (hw : RationalPlane K S w) (hp : RationalPlane K S p) (hd : RationalPlane K S d)
    (h : ∀ y ∈ S, MockCoefficients.wedge (w y) (d y) ≠ 0) :
    Ratio K S (fun y => MockCoefficients.slope (w y) (p y) (d y)) :=
  (hp.wedge hd).neg.div (hw.wedge hd) h

/-- Apply the fixed Betti matrix, without conjugating the varying comparison. -/
def betti (C : K × K × K × K) (w : Plane) : Plane :=
  ((C.1 : ℂ) * w.1 + (C.2.1 : ℂ) * w.2, (C.2.2.1 : ℂ) * w.1 + (C.2.2.2 : ℂ) * w.2)

theorem RationalPlane.betti {w : (σ → ℂ) → Plane} (hw : RationalPlane K S w)
    (C : K × K × K × K) : RationalPlane K S (fun y => MockCoefficients.betti C (w y)) :=
  ⟨((Ratio.const C.1).mul hw.1).add ((Ratio.const C.2.1).mul hw.2),
   ((Ratio.const C.2.2.1).mul hw.1).add ((Ratio.const C.2.2.2).mul hw.2)⟩


/-- The shear calculation in the independence lemma. The assumed transformations
are expressed solely in terms of comparison columns, with arbitrary fixed entries e. -/
theorem slopes_independent {e : τ → (σ → ℂ) → ℂ} {w p : ι → (σ → ℂ) → Plane}
    (hx : x ∈ S) (hr : PreservesRelations K x S)
    (he : ∀ i, Ratio K S (e i)) (hf : ∀ y ∈ S, ∀ i, e i y = e i x)
    (hw : ∀ i, RationalPlane K S (w i)) (hp : ∀ i, RationalPlane K S (p i))
    (C : ι → K × K × K × K)
    (hn : ∀ i, wedge (w i x) (betti (C i) (w i x)) ≠ 0)
    (hfix : ∀ y ∈ S, ∀ i, w i y = w i x)
    (hm : ∀ t : ι → ℂ, ∃ y ∈ S, ∀ i, p i y = p i x + t i • w i x) :
    AlgebraicIndependent (generated K (fun i => e i x))
      (fun i => slope (w i x) (p i x) (betti (C i) (w i x))) := by
  refine independent_of_motion
    (u := fun y i => slope (w i y) (p i y) (betti (C i) (w i y)))
    hx hr (Ratio.fixed_field he hf) (fun i => ?_) ?_
  · apply (hw i).slope (hp i) ((hw i).betti (C i))
    intro y hy
    simpa only [hfix y hy i] using hn i
  · intro v
    obtain ⟨y,hy,ht⟩ := hm (fun i => slope (w i x) (p i x) (betti (C i) (w i x)) - v i)
    refine ⟨y,hy,funext fun i => ?_⟩
    simp only [hfix y hy i, ht i, slope_shift _ _ _ _ (hn i), sub_sub_cancel]

end MockCoefficients
