module

public import MockCoefficients.ActiveField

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


open Jet Coordinates
variable {r : ℕ} {ι J : Type} [Fintype ι] [Fintype J] (D : PlaneData ι N r)

abbrev PlaneData.Used (g : CuspSpace N r) (L : ι → Option J) :=
  {j : J // ∃ i, L i = some j ∧ D.inShadow g i}

def PlaneData.labelFor (g : CuspSpace N r) (L : ι → Option J) (i : ι) :
    Option (D.Used g L) :=
  match h : L i with
  | none => none
  | some j => if hi : D.inShadow g i then some ⟨j,i,h,hi⟩ else none

omit [Fintype ι] [Fintype J] [NeZero N] in
theorem PlaneData.label_iff (g : CuspSpace N r) (L : ι → Option J)
    (i : ι) (j : D.Used g L) :
    D.labelFor g L i = some j ↔ L i = some j.val ∧ D.inShadow g i := by
  unfold PlaneData.labelFor
  split
  · simp_all
  · split <;> simp_all [Subtype.ext_iff]

omit [Fintype ι] [Fintype J] [NeZero N] in
theorem PlaneData.slope_restrict (g : CuspSpace N r) (L : ι → Option J)
    (x : J → ℂ) {i : ι} (hi : D.inShadow g i) :
    (D.labelFor g L i).elim 0 (fun j => x j.val) = (L i).elim 0 x := by
  unfold PlaneData.labelFor
  split <;> simp_all

def PlaneData.groupForm (g : CuspSpace N r) (L : ι → Option J)
    (z : ι → ℂ) (j : D.Used g L) : CuspSpace N r :=
  ∑ i, tag (D.labelFor g L) z j i • D.u i

omit [NeZero N] [Fintype J] in
theorem PlaneData.group_support (g : CuspSpace N r) (L : ι → Option J)
    (z : ι → ℂ) (hz : ∀ i, D.inShadow g i → z i ≠ 0) (j : D.Used g L) (i : ι) :
    D.u.repr (D.groupForm g L z j) i ≠ 0 ↔ L i = some j.val ∧ D.inShadow g i := by
  rw [PlaneData.groupForm,Module.Basis.repr_sum_self,tag_ne,D.label_iff]
  exact ⟨And.left,fun h => ⟨h,hz i h.2⟩⟩

omit [NeZero N] [Fintype J] in
theorem PlaneData.group_rows (g : CuspSpace N r) (L : ι → Option J)
    (z : ι → ℂ) (n : ℕ) (j : D.Used g L) :
    cuspRows N r (D.groupForm g L z j) n =
      forms (fun i => cuspRows N r (D.u i)) (D.labelFor g L) z n j := by
  simp [PlaneData.groupForm,map_sum,Finset.sum_apply,forms]

omit [NeZero N] in
theorem PlaneData.group_independent (g : CuspSpace N r) (L : ι → Option J)
    (z : ι → ℂ) (hz : ∀ i, D.inShadow g i → z i ≠ 0) :
    LinearIndependent ℂ (fun j => cuspRows N r (D.groupForm g L z j)) := by
  have ha : active (D.labelFor g L) z := by
    intro j
    obtain ⟨i,hi,hs⟩ := j.property
    exact ⟨i,(D.label_iff g L i j).mpr ⟨hi,hs⟩,hz i hs⟩
  have he : ∀ j, cuspRows N r (D.groupForm g L z j) =
      fun n => forms (fun i => cuspRows N r (D.u i)) (D.labelFor g L) z n j :=
    fun j => funext fun n => D.group_rows g L z n j
  simp_rw [he]
  exact forms_independent (cusp_rows_independent D.u.linearIndependent) ha

end Arithmetic
end MockCoefficients
