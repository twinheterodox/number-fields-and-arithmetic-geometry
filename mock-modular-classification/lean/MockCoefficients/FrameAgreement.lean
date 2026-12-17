module

public import MockCoefficients.FrameEuler

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Minors Monodromy PowerSeries
variable {K : Type} [Field K] {Y : ℕ} {f g u v : PowerSeries K}

def Agree (Y : ℕ) (f g : PowerSeries K) := ∀ n ≤ Y, coeff n f = coeff n g

theorem agree_self (f : PowerSeries K) : Agree Y f f := fun _ _ => rfl

theorem Agree.eq (h : Agree Y f g) : cut Y f = cut Y g :=
  funext fun n => h n.val (Nat.le_of_lt_succ n.isLt)

theorem Agree.mul (h : Agree Y f g) (h' : Agree Y u v) : Agree Y (f*u) (g*v) := by
  intro n hn
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  intro p hp
  have he := (mem_antidiagonal.mp hp).le.trans hn
  rw [h p.1 (le_of_add_le_left he),h' p.2 (le_of_add_le_right he)]

theorem Agree.sub (h : Agree Y f g) (h' : Agree Y u v) : Agree Y (f-u) (g-v) := by
  intro n hn
  rw [map_sub,map_sub,h n hn,h' n hn]

theorem Agree.neg (h : Agree Y f g) : Agree Y (-f) (-g) := by
  intro n hn
  rw [map_neg,map_neg,h n hn]

theorem Agree.euler (h : Agree Y f g) : Agree Y (Monodromy.euler f) (Monodromy.euler g) := by
  intro n hn
  rw [Monodromy.euler,Monodromy.euler,coeff_mk,coeff_mk,h n hn]

theorem agree_prod {ι : Type} (s : Finset ι) {a b : ι → PowerSeries K}
    (h : ∀ i, Agree Y (a i) (b i)) : Agree Y (∏ i ∈ s, a i) (∏ i ∈ s, b i) := by
  induction s using Finset.induction with
  | empty => simp only [prod_empty]; exact agree_self _
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (h _).mul ih

theorem agree_sum {ι : Type} (s : Finset ι) {a b : ι → PowerSeries K}
    (h : ∀ i, Agree Y (a i) (b i)) : Agree Y (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  intro n hn
  rw [map_sum,map_sum]
  exact sum_congr rfl fun i _ => h i n hn

end FrameSpan
end MockCoefficients
