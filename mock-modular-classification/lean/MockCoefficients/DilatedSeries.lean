module

public import MockCoefficients.NormalizeLevel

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


open Jet Coordinates Function
variable {M r w d t : ℕ} {F G : ℂ → ℂ}

def spread (t : ℕ) (a : ℕ → ℂ) (m : ℕ) := if t ∣ m then a (m/t) else 0

theorem spread_sum (ht : 0 < t) {u s : ℂ} {a : ℕ → ℂ}
    (hs : HasSum (fun n => a n * (u^t)^n) s) :
    HasSum (fun n => spread t a n * u^n) s := by
  refine ((mul_right_injective₀ ht.ne').hasSum_iff (f := fun n => spread t a n * u^n)
    (fun n hn => ?_)).mp ?_
  · have nd : ¬ t ∣ n := fun ⟨m,hm⟩ => hn ⟨m,hm.symm⟩
    simp [spread,nd]
  · apply hs.congr_fun
    intro n
    simp [spread,Nat.mul_div_cancel_left _ ht,pow_mul]

theorem normalized_q (hw : 0 < w) (t : ℕ) (z : ℂ) :
    Periodic.qParam w ((↑(w*t):ℂ)*z) = Periodic.qParam 1 z ^ t := by
  simp only [Periodic.qParam,← Complex.exp_nat_mul,Complex.ofReal_natCast,Complex.ofReal_one,
    Nat.cast_mul,div_one]
  congr 1
  have hn : (w:ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  field_simp

theorem normalized_bol (h : Maass (w*t) r F G) (c : CuspData w d F G) :
    FourierAt 1 (t*d) (bol r (dilate (w*t) F)) (spread t fun n =>
      (↑(w*t):ℂ)^(r+1) * ((((n:ℂ)-d)/w)^(r+1) * coeff w d r F G n)) := by
  have hw : 0 < w := by exact_mod_cast c.width
  have ht := Nat.pos_of_mul_pos_left h.level
  refine ⟨one_pos,fun z hz => ?_⟩
  have hs := ((c.bol_series h.toWithShadow).sum _ (dilate_upper h.level hz)).mul_left
    ((↑(w*t):ℂ)^(r+1))
  rw [normalized_q hw] at hs
  simp only [← mul_assoc,Complex.ofReal_natCast] at hs
  rw [bol_scaled h hz,pow_mul]
  rw [mul_left_comm,← mul_assoc]
  refine spread_sum ht ?_
  simpa only [← mul_assoc] using hs

theorem dilated_row (h : Maass (w*t) r F G) (c : CuspData w d F G) (n : ℕ) :
    rows 1 (restrictH (bol r (dilate (w*t) F))) n =
      if t ∣ n then (n:ℂ)^(r+1) * coeff w d r F G (n/t+d) else 0 := by
  have hs := normalized_bol h c
  rw [← entry_one hs.expansion n,hs.coeff,spread]
  simp only [Nat.dvd_add_left (dvd_mul_right t d)]
  have ht := Nat.pos_of_mul_pos_left h.level
  split
  · rename_i hn
    obtain ⟨m,rfl⟩ := hn
    rw [← Nat.mul_add,Nat.mul_div_cancel_left _ ht,Nat.mul_div_cancel_left _ ht]
    simp only [Nat.cast_add,add_sub_cancel_right,← mul_assoc,← mul_pow,Nat.cast_mul]
    have hw : (w:ℂ) ≠ 0 := by exact_mod_cast (show 0 < w by exact_mod_cast c.width).ne'
    field_simp
  · rfl

end Arithmetic
end MockCoefficients
