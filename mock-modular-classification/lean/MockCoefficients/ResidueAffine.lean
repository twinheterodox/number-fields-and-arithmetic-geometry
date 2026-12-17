module

public import MockCoefficients.AffineDescent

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

open Jet Coordinates Modular Modular.Weight
open scoped ComplexConjugate
variable {r m : ℕ} [NeZero m] {s t : Weight.Newform r}

def picked (w : Weight.Newform r) (hn : w.level*m^2 ∣ N) (u : ZMod m) : CuspSpace N r :=
  Modular.raise hn (Weight.pick u w.form)

omit [NeZero N] in
theorem picked_eq (w : Weight.Newform r) (hn : w.level*m^2 ∣ N) (u : ZMod m) :
    (picked w hn u : ℍ → ℂ) = selectQ (wt r) u w := rfl

omit [NeZero N] in
theorem picked_rows (w : Weight.Newform r) (hn : w.level*m^2 ∣ N) (u : ZMod m) (n : ℕ) :
    coeff (picked w hn u) n = if (n : ZMod m) = u then w.a n else 0 :=
  Weight.coeff_pick u w.form n

omit [NeZero N] in
theorem pick_first (w : Weight.Newform r) (hn : w.level*m^2 ∣ N) : picked w hn 1 ≠ 0 := by
  intro h
  have e := picked_rows w hn 1 1
  rw [h,Nat.cast_one,ite_eq_left rfl,w.a_one] at e
  exact zero_ne_one ((map_zero (Weight.coeffLinear r N 1)).symm.trans e)

theorem pick_algebraic (w : Weight.Newform r) (hn : w.level*m^2 ∣ N) (u : ZMod m) (j : ℤ) :
    rows N (picked w hn u) j ∈ algs := by
  apply allOver_rows_level (cusp_essential _) (cusp_allOver _ ?_)
  intro n
  change coeff (picked w hn u) (n+1) ∈ _
  rw [picked_rows]
  split
  · exact Weight.Theory.assemblyStep.algebraic w _
  exact zero_mem _

omit [NeZero N] in
theorem select_ratio (u : ZMod m) {c : ℂ}
    (h : ∀ n : ℕ, (n : ZMod m) = u → t.a n = c * s.a n) :
    selectQ (wt r) u t = c • selectQ (wt r) u s := by
  apply ((hasQ t.form).select (wt r) u).ext (((hasQ s.form).select (wt r) u).smul c)
  intro n
  split
  · exact h n ‹_›
  exact (mul_zero c).symm

theorem affine_by_residue (P : PrimitivePlane s) (Q : PrimitivePlane t)
    (hs : s.level*m^2 ∣ N) (ht : t.level*m^2 ∣ N)
    (hp : ∀ n : ℕ, (n : ZMod m) = 1 → t.a n = s.a n)
    {c : ℂ} (hc : c ≠ 0)
    (hm : ∀ n : ℕ, (n : ZMod m) = -1 → t.a n = c * s.a n) :
    ∃ A B : ℂ, A ∈ algs ∧ B ∈ algs ∧ B ≠ 0 ∧ P.β = A + B*Q.β := by
  have hu := select_ratio (s := s) (t := t) (1 : ZMod m) (c := 1)
    (fun n h => by rw [hp n h,one_mul])
  rw [one_smul] at hu
  have hv := select_ratio (s := s.bar) (t := t.bar) (-1 : ZMod m) (c := conj c)
    (fun n h => by rw [t.bar_a,s.bar_a,hm n h,map_mul])
  have hp' := P.selected hs 1
  have hq' := Q.selected ht 1
  rw [hu,hv,map_smulₛₗ,starRingEnd_self_apply,← mul_smul] at hq'
  have hs' : s.bar.level*m^2 ∣ N := by rw [s.bar_level]; exact hs
  obtain ⟨hf,hf'⟩ := select_algebraic P.essential hs P.algebraic 1
  obtain ⟨hg,hg'⟩ := select_algebraic Q.essential ht Q.algebraic 1
  exact affine_descend (v := picked s.bar hs' (-1)) (pick_first s hs)
    (pick_algebraic s hs 1) hf hg hf' hg' P.nonzero (mul_ne_zero Q.nonzero hc) hp' hq'
end Arithmetic
end MockCoefficients
