module

public import MockCoefficients.FrameClass
public import MockCoefficients.FrameClosure

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Arcs Jet Wronskian Monodromy Minors UpperHalfPlane CongruenceSubgroup PowerSeries
open scoped Matrix MatrixGroups Modular ModularForm
variable {Γ : Subgroup Change} {w b d k r : ℕ} {f B : PowerSeries ℂ}

def liftStep (B : PowerSeries ℂ) (d k r : ℕ) (f : PowerSeries ℂ) :=
  B * shifted d f - ((k:PowerSeries ℂ)-r)*euler B*f

theorem lift_rep (hw : 0 < w) (hB : Represents w 0 B (restrictH thetaSquare))
    {F : ℂ → ℂ} (hF : Represents w d f (restrictH F)) (k r : ℕ) :
    Represents w d (liftStep B d k r f) (restrictH (raising w k r F)) := by
  have hs := hB.mul (hF.shifted hw)
  have ht := (((represents_nat w k).sub (represents_nat w r)).mul (hB.euler hw)).mul hF
  rw [zero_add] at hs
  simp only [zero_add] at ht
  exact hs.sub ht

theorem Class.lift (h : Class Γ w d k b r f) (hΓ : Γ ≤ Gamma 4)
    (hw : 0 < w) (hB : Represents w 0 B (restrictH thetaSquare)) :
    Class Γ w d (k+3) b r (liftStep B d k r f) := by
  obtain ⟨F,hF,he⟩ := h
  obtain ⟨g,hg,ht⟩ := hF.raising hΓ
  have hx : restrictH (raising w k r F) = restrictH g := funext fun z => ht z z.im_pos
  refine ⟨g,hg,?_⟩
  rw [← hx]
  exact lift_rep hw hB he k r

theorem Class.neg (h : Class Γ w d k b r f) : Class Γ w d k b r (-f) := by
  simpa only [neg_one_smul] using h.scale (-1)

theorem class_sum {I : Type} (s : Finset I) {a : I → PowerSeries ℂ}
    (h : ∀ i ∈ s, Class Γ w d k b r (a i)) : Class Γ w d k b r (∑ i ∈ s, a i) := by
  induction s using Finset.induction with
  | empty => rw [sum_empty]; exact class_zero ..
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem class_prod {I : Type} (s : Finset I) {a : I → PowerSeries ℂ}
    (l : I → ℕ) (h : ∀ i ∈ s, Class Γ w d (l i) b r (a i)) :
    Class Γ w (s.card*d) (∑ i ∈ s, l i) (s.card*b) (s.card*r) (∏ i ∈ s, a i) := by
  induction s using Finset.induction with
  | empty => simpa using class_one Γ w
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,card_insert_of_notMem hi]
    simp only [add_mul,one_mul]
    rw [Nat.add_comm _ d,Nat.add_comm (card s*b),Nat.add_comm (card s*r)]
    exact (h i (mem_insert_self ..)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

end FrameSpan
end MockCoefficients
