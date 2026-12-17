module

public import MockCoefficients.FrameRank
public import MockCoefficients.FrameTotal

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Arcs Jet Monodromy Minors UpperHalfPlane PowerSeries
variable {w d e : ℕ} {f g : PowerSeries ℂ} {F G : ℍ → ℂ}

theorem Represents.mul (h : Represents w d f F) (h' : Represents w e g G) :
    Represents w (d+e) (f*g) (fun z => F z * G z) := by
  intro z
  have he := Expands.mul h h' z
  simpa only [pow_add,mul_mul_mul_comm (commonParam w z ^ d) (F z)
    (commonParam w z ^ e)] using he

theorem Represents.pow (h : Represents w d f F) (n : ℕ) :
    Represents w (d*n) (f^n) (fun z => F z ^ n) := by
  intro z
  have he := Expands.pow h n z
  simpa only [pow_mul,mul_pow] using he

theorem Represents.scale (h : Represents w d f F) (c : ℂ) :
    Represents w d (c • f) (fun z => c * F z) := by
  intro z
  have he := Expands.scale h c z
  simpa only [RingHom.id_apply,mul_left_comm c (commonParam w z ^ d)] using he

theorem Represents.sub (h : Represents w d f F) (h' : Represents w d g G) :
    Represents w d (f-g) (fun z => F z - G z) := by
  intro z
  have he := Expands.sub h h' z
  simpa only [mul_sub] using he

theorem Represents.add (h : Represents w d f F) (h' : Represents w d g G) :
    Represents w d (f+g) (fun z => F z + G z) := by
  simpa only [neg_one_smul,neg_one_mul,sub_neg_eq_add] using h.sub (h'.scale (-1))

theorem Represents.neg (h : Represents w d f F) :
    Represents w d (-f) (fun z => -F z) := by
  simpa only [neg_one_smul,neg_one_mul] using h.scale (-1)

theorem represents_one (w : ℕ) : Represents w 0 1 (fun _ => 1) := by
  intro z
  simpa only [pow_zero,mul_one] using expands_one (RingHom.id ℂ) (commonParam w) z

theorem represents_constant (w : ℕ) (c : ℂ) :
    Represents w 0 (C c) (fun _ => c) := by
  simpa only [PowerSeries.smul_eq_C_mul,mul_one] using (represents_one w).scale c

theorem represents_nat (w n : ℕ) : Represents w 0 n (fun _ => n) := by
  simpa only [map_natCast] using represents_constant w (n:ℂ)

theorem represents_sum {I : Type} (s : Finset I) {a : I → PowerSeries ℂ} {A : I → ℍ → ℂ}
    (h : ∀ i ∈ s, Represents w d (a i) (A i)) :
    Represents w d (∑ i ∈ s, a i) (fun z => ∑ i ∈ s, A i z) := by
  intro z
  have he := hasSum_sum (s := s) (fun i hi => h i hi z)
  simpa only [map_sum,Finset.sum_mul,Finset.mul_sum] using he

theorem represents_product {I : Type} (s : Finset I) {a : I → PowerSeries ℂ} {A : I → ℍ → ℂ}
    (h : ∀ i ∈ s, Represents w d (a i) (A i)) :
    Represents w (s.card*d) (∏ i ∈ s, a i) (fun z => ∏ i ∈ s, A i z) := by
  induction s using Finset.induction with
  | empty => simpa using represents_one w
  | @insert i s hi ih =>
    simp only [card_insert_of_notMem hi,add_mul,one_mul,prod_insert hi]
    rw [Nat.add_comm]
    exact (h i (mem_insert_self ..)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

end FrameSpan
end MockCoefficients
