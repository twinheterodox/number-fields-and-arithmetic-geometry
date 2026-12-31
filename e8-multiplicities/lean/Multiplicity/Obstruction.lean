module

public import Multiplicity.Base

@[expose] public section
noncomputable section
namespace Multiplicity
open Finset

theorem obstruction (b : ℕ) : ¬ poles b := by
  rintro (⟨a,p,ha,hp,he⟩ | ⟨r,d,p,ht,hp,he⟩)
  · have := Nat.le_of_dvd (by omega : 0 < a) (Nat.gcd_dvd_left a b)
    nlinarith
  · have hr : 0 < 2*r ∧ 2*r < d := by
      simp [branching] at ht
      omega
    have := Nat.le_of_dvd hr.1 (Nat.gcd_dvd_left (2*r) b)
    omega

theorem Induced.zero (z : Induced) : z.value = 0 := by
  by_contra h
  exact obstruction _ (z.criterion h)

end Multiplicity
