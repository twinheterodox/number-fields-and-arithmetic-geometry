module

public import MockCoefficients.SelectClass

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
variable {L m r : ℕ} [NeZero L] [NeZero m]

theorem algebraic_std (a : ZMod m) : ZMod.stdAddChar a ∈ algs := by
  rw [← ZMod.natCast_zmod_val a,← Int.cast_natCast,ZMod.stdAddChar_coe]
  have e : Complex.exp (2 * Real.pi * Complex.I * ((a.val:ℤ):ℂ) / m) =
      rot (((a.val:ℤ):ℚ)/m) := by
    rw [rot]
    push_cast
    rw [mul_div_assoc]
  rw [e]
  exact mem_algebraicClosure_iff.mpr (algebraic_rot _)

theorem select_algebraic (hf : Essential L k f) (hn : L*m^2 ∣ N)
    (ha : ∀ i, rows L f i ∈ algs) (u : ZMod m) :
    Essential N k (Modular.selectQ k u f) ∧
      ∀ i, rows N (Modular.selectQ k u f) i ∈ algs := by
  obtain ⟨hs,he⟩ := Essential.combination (shift_essential hf hn)
    (fun b => ZMod.stdAddChar (-(u*b))) Finset.univ
  rw [Modular.selectQ]
  refine ⟨hs.smul _,fun i => ?_⟩
  rw [row_smul hs.weak,he,Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
  apply mul_mem (inv_mem (natCast_mem _ _))
  apply sum_mem
  intro b _
  exact mul_mem (algebraic_std _) (shift_algebraic hf hn ha b i)

omit [NeZero N] in
theorem PrimitivePlane.selected {w : Modular.Weight.Newform r} (P : PrimitivePlane w)
    (hn : w.level*m^2 ∣ N) (u : ZMod m) :
    classAt (Gamma1 N) r (Modular.selectQ (Modular.Weight.wt r) u P.v) +
      P.β • classAt (Gamma1 N) r (Modular.selectQ (Modular.Weight.wt r) u w) =
      P.t • antiAt N r (Modular.selectQ (Modular.Weight.wt r) (-u) w.bar) := by
  rw [← select_hol hn,← select_hol hn,← select_anti hn,← map_smul (selectClass hn r u),
    ← map_add,← map_smul (selectClass hn r u),P.relation]
  rfl
end Arithmetic
end MockCoefficients
