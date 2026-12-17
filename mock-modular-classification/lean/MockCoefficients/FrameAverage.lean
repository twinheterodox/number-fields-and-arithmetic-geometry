module

public import MockCoefficients.FrameCalculus
public import MockCoefficients.FrameBracket

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Arcs Jet Monodromy Minors UpperHalfPlane CongruenceSubgroup PowerSeries
open scoped Matrix MatrixGroups Modular ModularForm

variable {Γ : Subgroup Change} {q w : ℕ}

theorem class_moved_prod (hw : 0 < w) (hq : 0 < q) (hΓ : Γ ≤ Gamma (4*q^2*w))
    (s : Finset ℕ) :
    Class Γ w 0 (s.card*2) 0 0 (∏ i ∈ s, moved q i P) := by
  have h (i : ℕ) (_ : i ∈ s) : Class Γ w 0 2 0 0 (moved q i P) :=
    .of_scalar (moved_den_scalar hw hq i hΓ) (moved_P hw _ _)
  simpa only [sum_const,smul_eq_mul,mul_zero] using class_prod s (fun _ => 2) h

theorem class_shield (hw : 0 < w) (hq : 0 < q) (hΓ : Γ ≤ Gamma (4*q^2*w)) :
    Class Γ w 0 (2+q*2) 0 0 (shield q) := by
  simpa only [shield,card_range,Nat.add_zero] using
    (Q_class hw hq hΓ).mul (class_moved_prod hw hq hΓ (range q))

theorem class_difference (hw : 0 < w) (hq : 0 < q) (hΓ : Γ ≤ Gamma (4*q^2*w))
    {j : ℕ} (hj : j ∈ range q) :
    Class Γ w 0 (2+q*2) 0 0 (difference q j) := by
  have h₁ := (Class.of_scalar (moved_num_scalar hw hq j hΓ) (moved_Q hw _ _)).mul
    (P_class hw hq hΓ)
  have h₂ := (Q_class hw hq hΓ).mul
    (Class.of_scalar (moved_den_scalar hw hq j hΓ) (moved_P hw _ _))
  have ht := (h₁.sub h₂).mul (class_moved_prod hw hq hΓ ((range q).erase j))
  rw [card_erase_of_mem hj,card_range,show 2+2+(q-1)*2 = 2+q*2 by omega] at ht
  exact ht

theorem class_average (hw : 0 < w) (hq : 0 < q) (hΓ : Γ ≤ Gamma (4*q^2*w)) (n : ℕ) :
    Class Γ w 0 ((2+q*2)*n) 0 0 (average q n) := by
  rw [average,← PowerSeries.smul_eq_C_mul]
  apply Class.scale
  apply class_sum
  exact fun j hj => by simpa only [zero_mul] using (class_difference hw hq hΓ hj).pow n

end FrameSpan
end MockCoefficients
