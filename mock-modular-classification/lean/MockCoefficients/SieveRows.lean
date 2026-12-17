module

public import MockCoefficients.JointClasses
public import MockCoefficients.ExpansionDensity

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Eigenforms
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
open Finset Filter UpperHalfPlane
open scoped Classical ComplexConjugate ModularForm Modular
variable {r M N : ℕ}

open Arithmetic Jet Arcs Coordinates
variable [NeZero N] {g : CuspSpace N r}
variable {L : Copy r N → Option (ActiveClass g)}

def activeLabel (g : CuspSpace N r) (i : Copy r N) : Option (ActiveClass g) :=
  match h : tag i with
  | none => none
  | some j => if hi : (shadowBasis N r).repr g i ≠ 0 then some ⟨j,i,h,hi⟩ else none

theorem activeLabel_iff (i : Copy r N) (j : ActiveClass g) :
    activeLabel g i = some j ↔
      Twisted i.f (representative j.val) ∧ (eigenBasis N r).repr g i.bar ≠ 0 := by
  rw [← tag_some,← paired_coordinate]
  unfold activeLabel
  split <;> simp_all [Subtype.ext_iff,and_comm]

variable [Fintype (Copy r N)]

theorem sieve_rows {A : ℕ} (D : Density.TwistData A.primeFactors A (activeLabel g))
    (ha : ∀ i, D.a i = coeffs i.f) (hd : ∀ i, D.d i = i.d)
    (B : ActiveClass g → CuspSpace N r) (hs : exactSupport g B) :
    ∃ w : Copy r N → ℂ, ∀ n j,
      cuspRows N r (B j) n = MockCoefficients.forms D.old (activeLabel g) w (n+1) j := by
  let w (i : Copy r N) := (activeLabel g i).elim 0 (fun j => (eigenBasis N r).repr (B j) i)
  refine ⟨w,fun n j => ?_⟩
  have htag (i : Copy r N) : MockCoefficients.tag (activeLabel g) w j i =
      (eigenBasis N r).repr (B j) i := by
    unfold MockCoefficients.tag
    by_cases he : activeLabel g i = some j
    · rw [ite_eq_left he]
      unfold w
      rw [he]
      rfl
    have hz := not_not.mp (mt ((hs j i).trans (activeLabel_iff i j).symm).mp he)
    rw [ite_eq_right he,hz]
  rw [← cusp_row,cusp_basis_rows (eigenBasis N r)]
  exact sum_congr rfl fun i _ => by
    rw [htag,eigenBasis_rows,Density.TwistData.old,ha,hd]

end Eigenforms
end MockCoefficients
