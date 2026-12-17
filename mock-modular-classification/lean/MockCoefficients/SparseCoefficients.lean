module

public import MockCoefficients.ResidueCoefficients
public import MockCoefficients.Rank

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
variable {r w t d e : ℕ} {F G : ℂ → ℂ}

def sequence (w d r : ℕ) (F G : ℂ → ℂ) (i : ℕ) :=
  positivePart w d r F G (i+1)

theorem unit_data {M : ℕ} (h : Maass M r F G) :
    ∃ e, CuspData (↑(1:ℕ)) e (dilate M F) (newShadow M r G) := by
  apply at_infinity (dilate_maass h) one_pos
  apply translate_period (k := -(r:ℤ))
  exact dilate_invariant h _ ((Gamma1_mem _ _).mpr (by simp))

theorem sparse_coefficient (h : Maass (w*t) r F G) (c : CuspData w d F G)
    (b : CuspData (↑(1:ℕ)) e (dilate (w*t) F) (newShadow (w*t) r G))
    {n : ℕ} (hn : 0 < n) :
    positivePart 1 e r (dilate (w*t) F) (newShadow (w*t) r G) n =
      if t ∣ n then positivePart w d r F G (n/t) else 0 := by
  have hx := dilated_row h c n
  rw [actual_jet (dilate_maass h).toWithShadow b,Nat.cast_one,div_one] at hx
  apply mul_left_cancel₀ (pow_ne_zero (r+1) (show (n:ℂ) ≠ 0 by exact_mod_cast hn.ne'))
  rw [hx]
  split <;> simp [positivePart]

theorem sparse_field (h : Maass (w*t) r F G) (c : CuspData w d F G)
    (b : CuspData (↑(1:ℕ)) e (dilate (w*t) F) (newShadow (w*t) r G))
    (K : IntermediateField ℚ ℂ) :
    generated K (sequence 1 e r (dilate (w*t) F) (newShadow (w*t) r G)) =
      generated K (sequence w d r F G) := by
  have ht := Nat.pos_of_mul_pos_left h.level
  apply le_antisymm
  · apply generated_mono le_sup_left
    intro i
    rw [sequence,sparse_coefficient h c b (Nat.succ_pos i)]
    split
    · rename_i hi
      have hp := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos i) hi) ht
      have hv := member_generated K (sequence w d r F G) ((i+1)/t-1)
      rw [sequence,Nat.sub_add_cancel hp] at hv
      exact hv
    · exact zero_mem _
  · apply generated_mono le_sup_left
    intro i
    have hx := member_generated K (sequence 1 e r (dilate (w*t) F) (newShadow (w*t) r G))
      (t*(i+1)-1)
    rw [sequence,Nat.sub_add_cancel (mul_pos ht (Nat.succ_pos i)),
      sparse_coefficient h c b (mul_pos ht (Nat.succ_pos i)),ite_eq_left (dvd_mul_right _ _),
      Nat.mul_div_cancel_left _ ht] at hx
    exact hx

theorem depth_independent {M : ℕ} (h : Maass M r F G) (c : CuspData w d F G)
    (b : CuspData w e F G) : sequence w d r F G = sequence w e r F G := by
  have hw : 0 < w := by exact_mod_cast c.width
  let : NeZero w := ⟨hw.ne'⟩
  funext i
  have hn : ((↑(i+1):ℂ)/w)^(r+1) ≠ 0 :=
    pow_ne_zero _ (div_ne_zero (by exact_mod_cast (Nat.succ_pos i).ne') (by exact_mod_cast hw.ne'))
  exact mul_left_cancel₀ hn ((actual_jet h.toWithShadow c (i+1)).symm.trans
    (actual_jet h.toWithShadow b _))

end Arithmetic
end MockCoefficients
