module

public import MockCoefficients.FrameZero
public import MockCoefficients.FrameFullCut

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open CongruenceSubgroup

theorem length_scale {N K b k a U : ℕ} (hu : 1 ≤ U)
    (hk : k ≤ K*U) (ha : a ≤ b*U) : length N k a ≤ length N K b * U := by
  let t := (Gamma N).index
  have h₁ : a+1 ≤ (b+1)*U := by rw [add_mul,one_mul]; omega
  have h₂ : k+2*t+12*(a+1) ≤ (K+2*t+12*(b+1))*U := by
    rw [add_mul,add_mul, Nat.mul_assoc 12]
    exact Nat.add_le_add (Nat.add_le_add hk (Nat.le_mul_of_pos_right _ hu))
      (Nat.mul_le_mul_left _ h₁)
  unfold length
  dsimp only
  rw [Nat.mul_assoc (2*N)]
  apply Nat.mul_le_mul_left
  rw [add_mul,add_mul,one_mul, Nat.mul_assoc (Gamma N).index]
  exact Nat.add_le_add (Nat.add_le_add h₁ (Nat.mul_le_mul_left _ h₂)) hu

theorem dimension_budget (N r m L p q T b : ℕ) :
    (r*(4*m)+1) * length N (2*L+7*(r*(4*m))+cost p q*T) (4*m*b) ≤
      length N (2+7*r+cost p q) b * (r*(4*m)+1)*(L+T+4*m+1) := by
  rw [Nat.mul_comm (length _ _ _) (r*(4*m)+1),Nat.mul_assoc (r*(4*m)+1)]
  apply Nat.mul_le_mul_left
  apply length_scale (by omega)
  · rw [add_mul,add_mul,Nat.mul_assoc 7]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))) (Nat.mul_le_mul_left _ (by omega))
  · rw [Nat.mul_comm (4*m)]
    exact Nat.mul_le_mul_left _ (by omega)

end FrameSpan
end MockCoefficients
