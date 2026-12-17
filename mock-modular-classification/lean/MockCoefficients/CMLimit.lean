module

public import MockCoefficients.CMOperator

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

open Jet Coordinates Projection Filter
open scoped Matrix ComplexConjugate Topology
variable {M p r : ℕ} {F G H J : ℂ → ℂ} {a c : ℂ}

theorem LimitPart.sum {ι : Type} {u : ι → ℍ → ℂ} {b : ι → ℂ} {s : Finset ι}
    (h : ∀ i ∈ s, LimitPart (u i) (b i)) :
    LimitPart (∑ i ∈ s, u i) (∑ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨0,.zero,by rw [sub_zero]; exact tendsto_const_nhds⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

theorem LimitPart.average_zero (hf : LimitPart (restrictH F) a) (hp : 0 < p) :
    LimitPart (restrictH (project (1:ℕ) p 0 F)) a := by
  have h (j : ℕ) (_ : j ∈ Finset.range p) :=
    (hf.move_of one_pos ((j:ℚ)/p)).smul ((p:ℂ)⁻¹)
  have hsum := LimitPart.sum h
  have he : (∑ _j ∈ Finset.range p, (p:ℂ)⁻¹ * a) = a := by
    have hn : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    simp [hn]
  rw [he] at hsum
  convert hsum using 1
  funext z
  simp [restrictH,project,average,phase,Finset.mul_sum,Finset.sum_apply,
    move,affine,Projection.shift]

theorem LimitPart.remove (hf : LimitPart (restrictH F) a) (hp : 0 < p) (c : ℂ) :
    LimitPart (restrictH (removeTrace p c F)) ((1+c)*a) := by
  rw [add_mul,one_mul]
  have hd : LimitPart (restrictH (dilate (p^2) F)) a := by
    rw [dilate_move (pow_pos hp 2)]
    exact hf.move_of _ _
  exact (hf.average_zero hp).add (hd.smul c)

end Arithmetic
end MockCoefficients
