module

public import Multiplicity.Cyclic

@[expose] public section
noncomputable section
namespace Multiplicity
open Finset
variable {k : ℕ} {m : Labels k → ℕ}

theorem Marks.regular (f : Marks k) : regularNine f.n f.h := by
  rcases f.allowed with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b] <;> unfold regularNine <;> decide +kernel

theorem OrbitTest.identify {p : ℕ} (t : OrbitTest p) (hp : 30 < p) : t.sameOrbit := by
  by_contra h
  have h1 : (30 : ℝ) < p := by exact_mod_cast hp
  have h2 : 30 < (p : ℝ)^3 := by nlinarith [pow_le_pow_left₀ (by norm_num) h1.le 3]
  have h3 : 18 * ((p : ℝ)^3 - 1) < (p : ℝ)^9 - 1 := by
    rw [show (9 : ℕ) = 3 * 3 by rfl, pow_mul]
    nlinarith [mul_nonneg (show 0 ≤ (p : ℝ)^3 by positivity)
      (sq_nonneg ((p : ℝ)^3 - 1))]
  linarith [t.orthogonal h, t.exceptional]

theorem witness {f : Marks k} {o : Ordinary m} (a : Induction f o) :
    0 < o.mass (diagonal firstLabel) := by
  let v := a.induction f.regular (fun i => (a.localTest i).identify (f.large i))
  obtain ⟨x,j,h⟩ := v.nonzero
  have hs := v.evaluation _ (v.moves x 0 j (by simpa using h))
  obtain ⟨t,ht⟩ : ∃ t, 0 < (o.row (diagonal firstLabel) t).mult := by
    by_contra! he
    exact hs (sum_eq_zero fun t _ => v.support _ _ (Nat.eq_zero_of_le_zero (he t)))
  apply mul_pos (by norm_num)
  refine lt_of_lt_of_le ?_ (single_le_sum (fun _ _ => Row.nonneg _) (mem_univ t))
  have hstab := (o.row (diagonal firstLabel) t).pos
  unfold Row.weight
  positivity

end Multiplicity
