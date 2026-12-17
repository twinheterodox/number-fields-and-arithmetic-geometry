module

public import MockCoefficients.IndexTwo

public import MockCoefficients.DegreeSlopes
public import MockCoefficients.WeakOrbit

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Period
open IntermediateField Cardinal
variable {K E : IntermediateField ℚ ℂ} {ι : Type}

open Arithmetic
abbrev PairMatrix := Matrix.GeneralLinearGroup (Fin 2) ℂ
attribute [local instance 2000] MockCoefficients.numeralTwo in
abbrev tauLine : ℂ := 2 * Real.pi * Complex.I
def piField := algs ⊔ adjoin ℚ ({(Real.pi : ℂ)} : Set ℂ)

def entries (P : ι → PairMatrix) : Entries ι
  | none => tauLine
  | some (i,j,k) => (P i).val j k

theorem tau_ne : tauLine ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

theorem pi_le {x : Entries ι} (h : x none = tauLine) : piField ≤ base algs x := by
  have hk : algs ≤ base algs x := le_sup_left
  apply sup_le hk
  apply adjoin_le_iff.mpr
  apply Set.singleton_subset_iff.mpr
  have hi : Complex.I ∈ algs := mem_algebraicClosure_iff.mpr
    (IsAlgebraic.of_pow (by decide : 0 < 2)
      (by rw [Complex.I_sq]; exact isAlgebraic_one.neg))
  have h₂ : (2 : ℂ) ∈ algs := by simp
  have hz : tauLine ∈ base algs x := h ▸ member_generated algs (fun j => fixed j x) none
  exact (Delta.unit_iff (hk (algs.mul_mem h₂ hi)) (mul_ne_zero two_ne_zero Complex.I_ne_zero)).mp
    (by convert hz using 1; unfold tauLine; ring)

theorem det_entries (P : ι → PairMatrix) (i : ι) :
    det i (entries P) = (P i).val.det := by
  rw [Matrix.det_fin_two]
  rfl

theorem det_entries_ne (P : ι → PairMatrix) (i : ι) :
    det i (entries P) ≠ 0 := by
  rw [det_entries]
  exact (Matrix.isUnit_iff_isUnit_det _ |>.mp (P i).isUnit).ne_zero

end Period
end MockCoefficients
