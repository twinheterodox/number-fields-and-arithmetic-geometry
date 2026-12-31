module

public import Multiplicity.Action

@[expose] public section
noncomputable section
namespace Multiplicity
open Finset

variable {c n : ℕ}

theorem inverse_degree (hn : n = 133 ∨ n = 247) (hc : c ∣ n) :
    ∃ e, (e*c)%60 = 1 := by
  obtain ⟨d,hd⟩ := hc
  obtain ⟨u, hu⟩ : ∃ u, (u*n)%60 = 1 := by
    rcases hn with rfl | rfl
    · exact ⟨37,rfl⟩
    · exact ⟨43,rfl⟩
  exact ⟨u*d, by rw [mul_assoc, mul_comm d, ← hd, hu]⟩

theorem Pairing.matching (p : Pairing c) (hn : n = 133 ∨ n = 247) (hc : c ∣ n) :
    p.top = p.bottom := by
  obtain ⟨e,he⟩ := inverse_degree hn hc
  let x : Fin p.vertices ≃ Fin p.vertices :=
    ⟨p.power c, p.power e, fun t => by rw [p.compose, he, p.one],
      fun t => by rw [p.compose, mul_comm, he, p.one]⟩
  have h (t) : (∑ l, ∑ y, if p.image t y = l then p.ordinary t y else 0) =
      ∑ y, p.ordinary t y := by rw [sum_comm]; simp
  unfold bottom top
  conv_rhs => rw [sum_comm]
  simp_rw [h, p.test]
  exact Equiv.sum_comp x (fun t => ∑ y, p.ordinary t y)

theorem Toral.zero (t : Toral n) (hn : n = 133 ∨ n = 247) : t.nontrivial = 0 := by
  by_contra h
  obtain ⟨r,hr,ha,hb⟩ := t.regular h
  have hc : n.Coprime 60 := by rcases hn with rfl | rfl <;> decide
  have : r = 1 := (Nat.Coprime.of_dvd ha (dvd_refl 60) hc).eq_one_of_dvd hb
  omega

theorem TrivialReturns.cancel (t : TrivialReturns) : t.trace true = t.trace false := by
  simp only [trace, t.residue]

theorem Angular.full (a : Angular) : a.weight = 1 := by
  have h : (0 : ℝ) < a.order := by exact_mod_cast a.positive
  exact (div_eq_one_iff_eq h.ne').mpr (by exact_mod_cast a.orbit)

theorem Step.compare {u : Tower n} {i j r} (s : Step u i j r)
    (hn : n = 133 ∨ n = 247) (hi : i ∣ j) (hj : j ∣ n) :
    ((u.space i).dim : ℝ) ≤ (u.space j).trace r := by
  have hc : j/i ∣ n := dvd_trans ⟨i, (Nat.div_mul_cancel hi).symm⟩ hj
  have he := s.stable.matching hn hc
  rw [s.above, s.below, s.upper.zero, s.lower.zero, (s.torus true).zero hn,
    (s.torus false).zero hn, s.trivial.cancel] at he
  simp only [Angular.full, prod_const_one, mul_one, add_zero, add_left_inj] at he
  rw [he, ← s.restriction]
  exact single_le_sum (f := fun l => (s.copies l : ℝ)) (fun _ _ => by positivity)
    (mem_univ _)

end Multiplicity
