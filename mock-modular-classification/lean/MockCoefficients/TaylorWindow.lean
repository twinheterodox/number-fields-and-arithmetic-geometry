module

public import MockCoefficients.TaylorSelection
public import MockCoefficients.TaylorCoordinate

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function Matrix Module
open scoped Classical

open Monodromy Filter
variable {m b r q C : ℕ}

/-- Rectangular subfamily of the weighted homogeneous monomials of degree 4rm. -/
abbrev Window (r m : ℕ) := Fin (2*m) × Fin (2*r*m+1)
def heightIndex (i : Window r m) := i.1.val
def slopeIndex (i : Window r m) := i.2.val
def baseIndex (i : Window r m) := r*(4*m - heightIndex i) - slopeIndex i

theorem window_injective (r m : ℕ) :
    Injective (fun i : Window r m => (baseIndex i,slopeIndex i,heightIndex i)) := by
  intro i j h
  have e := (Prod.mk.inj (Prod.mk.inj h).2)
  exact Prod.ext (Fin.ext e.2) (Fin.ext e.1)

theorem height_bound (i : Window r m) : heightIndex i ≤ 4*m := by
  unfold heightIndex
  have := i.1.isLt
  omega

theorem window_weight (i : Window r m) :
    baseIndex i + slopeIndex i = r*(4*m-heightIndex i) := by
  apply Nat.sub_add_cancel
  calc
    slopeIndex i ≤ 2*r*m := Nat.le_of_lt_succ i.2.isLt
    _ = r*(2*m) := by ring
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      unfold heightIndex
      have := i.1.isLt
      omega

theorem slope_bound (i : Window r m) : slopeIndex i ≤ r*(4*m) :=
  (Nat.le_add_left _ _).trans ((window_weight i).le.trans
    (Nat.mul_le_mul_left r (Nat.sub_le _ _)))

def saving (r m L : ℕ) := m*(2*r*m+1)*(L+1)

theorem window_size (r m L : ℕ) :
    Fintype.card (Window r m × Fin (L+1)) = 2 * saving r m L := by
  simp only [Window,Fintype.card_prod,Fintype.card_fin,saving]
  ring

theorem saving_positive (hm : 0 < m) (r L : ℕ) : 0 < saving r m L := by
  unfold saving
  positivity

theorem linear_saving (hC : 0 < C) (hb : 0 < b) (hq : 2 ≤ q)
    (hm : m = 4*C*q*b) (r : ℕ) :
    C*(r*(4*m)+1)*(1+q*b) < m*(2*r*m+1) := by
  have hq' : 2 ≤ q*b := le_trans hq (Nat.le_mul_of_pos_right q hb)
  have h₁ : 2*(1+q*b) < 4*(q*b) := by omega
  calc
    C*(r*(4*m)+1)*(1+q*b) ≤ C*(2*(2*r*m+1))*(1+q*b) := by
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_left
      nlinarith
    _ = C*(2*(1+q*b))*(2*r*m+1) := by ring
    _ < C*(4*(q*b))*(2*r*m+1) := by gcongr
    _ = m*(2*r*m+1) := by rw [hm]; ring

theorem span_budget (hC : 0 < C) (hb : 0 < b) (hq : 2 ≤ q)
    (hm : m = 4*C*q*b) (r : ℕ) :
    ∀ᶠ L : ℕ in atTop, C*(r*(4*m)+1)*(L+q*(b*L+4*m)+4*m+1) ≤ saving r m L := by
  have h := linear_saving hC hb hq hm r
  filter_upwards [eventually_ge_atTop (C*(r*(4*m)+1)*(q*(4*m)+4*m+1))] with L hl
  have hh := Nat.mul_le_mul_right L (Nat.succ_le_iff.mpr h)
  calc
    _ = C*(r*(4*m)+1)*(1+q*b)*L + C*(r*(4*m)+1)*(q*(4*m)+4*m+1) := by ring
    _ ≤ C*(r*(4*m)+1)*(1+q*b)*L + L := Nat.add_le_add_left hl _
    _ = (C*(r*(4*m)+1)*(1+q*b)+1)*L := by ring
    _ ≤ _ := hh.trans (Nat.mul_le_mul_left _ (Nat.le_succ L))

end Minors
end MockCoefficients
