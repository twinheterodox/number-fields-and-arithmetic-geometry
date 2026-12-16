module

public import MixedDerivatives.Charts
public import Mathlib.RingTheory.Derivation.Lie

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset

open Jet
variable {R K : Type} [CommRing R] [Field K] {p N l g : ℕ}
    {r : Reduction R K p} {x z : Fin g → R} {s : ℕ → ℕ} {F : Fields R}

variable {O : Type} [CommRing O] {y : Fin g → R}

variable [IsDomain R] [CharZero R]

theorem curve_cross (P Q : Derivation ℤ R R) {a b c : R} (hc : b^2 = a^N-1)
    (hz : c*b=1) (j : ℕ) :
    P (c*a^j) * Q a = Q (c*a^j) * P a := by
  have hy : P b * Q a = Q b * P a := by
    apply mul_left_cancel₀ (by norm_num : (2:R) ≠ 0)
    rw [← mul_assoc,← mul_assoc,ordinate_rule P hc hz,ordinate_rule Q hc hz]
    ring
  have hv (D : Derivation ℤ R R) : b*D c = -(c*D b) := by
    have h := congrArg D hz
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,D.map_one_eq_zero,add_comm] at h
    exact eq_neg_of_add_eq_zero_left h
  have hv' : P c * Q a = Q c * P a := by
    apply mul_left_cancel₀ (right_ne_zero_of_mul_eq_one hz)
    rw [← mul_assoc,← mul_assoc,hv,hv,neg_mul,neg_mul,mul_assoc,mul_assoc,hy]
  simp only [Derivation.leibniz,Derivation.leibniz_pow,nsmul_eq_mul,smul_eq_mul]
  linear_combination a^j*hv'

theorem germ_commute {a b : ℕ} (t : Germ p N x y O) (hs : N = 2*g+1)
    (hz : ∀ i, z i * y i = 1) (P Q : Derivation ℤ R R)
    (hP : dualAt N a x z P) (hQ : dualAt N b x z Q)
    (hp : ∀ u ∈ t.B, P u = 0) (hq : ∀ u ∈ t.B, Q u = 0) :
    Function.Commute P Q := by
  have hi : Function.Injective x := t.distinct_under (RingHom.id R)
  let v := fun i => z i * ⁅P,Q⁆ (x i)
  have hv : v = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hi
    intro j
    have hj : 2*(j.val+1) < N := by omega
    have h1 : P (traceForm x z (j.val+1) (Q ∘ x)) -
        Q (traceForm x z (j.val+1) (P ∘ x)) = 0 := by
      rw [hQ _ (by omega) hj,hP _ (by omega) hj]
      split_ifs <;> simp
    simp only [traceForm,Nat.add_sub_cancel,Function.comp_apply,map_sum] at h1
    rw [← sum_sub_distrib] at h1
    refine Eq.trans (sum_congr rfl fun i _ => ?_) h1
    simp only [v,Derivation.commutator_apply,Derivation.leibniz,smul_eq_mul]
    have h := curve_cross P Q (t.relation i) (hz i) j.val
    simp only [Derivation.leibniz,smul_eq_mul] at h
    linear_combination -h
  have hx (i : Fin g) : ⁅P,Q⁆ (x i) = 0 :=
    (mul_eq_zero.mp (show z i * ⁅P,Q⁆ (x i) = 0 from congrFun hv i)).resolve_left
      (left_ne_zero_of_mul_eq_one (hz i))
  have h0 (u : R) (hu : u ∈ t.B) : ⁅P,Q⁆ (u) = 0 := by
    rw [Derivation.commutator_apply,hq u hu,hp u hu,map_zero,map_zero,sub_self]
  intro w
  apply sub_eq_zero.mp
  exact t.generated (RingHom.id R) ⁅P,Q⁆ h0 hz hx (fun u hu he =>
    hu (by rw [show u = 0 from Subtype.ext he];exact dvd_zero _)) w

def Germ.frame (t : Germ p N x y O) (hs : N = 2*g+1)
    (hz : ∀ i, z i * y i = 1) (D : ℕ → Derivation ℤ R R)
    (hd : ∀ i, dualAt N (s i) x z (D i)) (hc : ∀ i, ∀ u ∈ t.B, D i u = 0) :
    Fields R :=
  ⟨D, fun i j => germ_commute t hs hz _ _ (hd i) (hd j) (hc i) (hc j)⟩
end MixedDerivatives
