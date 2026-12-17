module

public import MockCoefficients.RowMinimal
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Monodromy
open Polynomial Finset Function
open scoped Classical

variable {Ω : Set (Row × ℂ)} {n m : ℕ}

theorem LeastStep.ratio (hl : LeastStep Ω n)
    (hx : (fun v : Row => v.1 ^ m) ∈ leads Ω (n+1))
    (hy : (fun v : Row => v.2 ^ m) ∈ leads Ω (n+1)) :
    ∃ R, Regular R ∧ ∀ p, Relation Ω (n+1) p →
      ∀ v, (p v).coeff n = (p v).coeff (n+1) * R v := by
  obtain ⟨p,hp,ep⟩ := hx
  obtain ⟨q,hq,eq⟩ := hy
  have e := hl.cross hp hq
  simp only [ep,eq] at e
  obtain ⟨R,hR,h⟩ := regular_quotient (hp.2.1 n) (hq.2.1 n) e
  refine ⟨R,hR,?_⟩
  intro a ha v
  apply sub_eq_zero.mp
  apply (Regular.fst.pow m).cancel
    ((ha.2.1 n).sub ((ha.2.1 (n+1)).mul hR)) (u := (1,0)) (by simp) _ v
  intro w
  have he := hl.cross ha hp w
  rw [ep,h] at he
  rw [mul_sub,he]
  ring

theorem LeastStep.correction (hl : LeastStep Ω n)
    (hx : (fun v : Row => v.1 ^ m) ∈ leads Ω (n+1))
    (hy : (fun v : Row => v.2 ^ m) ∈ leads Ω (n+1)) :
    ∃ R, Regular R ∧ ∀ u a, Moves Ω u a → Surjective u → ∀ v, R v - R (u v) = a v := by
  obtain ⟨R,hR,h⟩ := hl.ratio hx hy
  obtain ⟨p,hp,ep⟩ := hx
  let c : ℂ := ((n+1:ℕ):ℂ)
  have hc : c ≠ 0 := by unfold c; exact_mod_cast Nat.succ_ne_zero n
  refine ⟨_,(Regular.scalar c⁻¹).mul hR,?_⟩
  intro u a hu hsur v
  obtain ⟨v₀,hv₀⟩ := hsur (1,0)
  have hfg := (hR.sub (hR.comp hu.1 hu.2.1)).sub ((Regular.scalar c).mul hu.2.2.1)
  have hz : ∀ w, (u w).1 ^ m * (R w - R (u w) - c * a w) = 0 := by
    intro w
    have he := h _ (hp.translate hu) w
    rw [taylor_next (hp.1 _),taylor_top (hp.1 _),h _ hp,ep] at he
    dsimp only [c]
    linear_combination -he
  have he := (hu.1.pow m).cancel hfg (u := v₀) (by simp [hv₀]) hz v
  rw [← mul_sub,sub_eq_zero.mp he,inv_mul_cancel_left₀ hc]

theorem orbit_correction (hd : DenseRows Ω) (h : ¬ LeastStep Ω n)
    {t : ℕ → ℂ} (ht : Injective t)
    (hu : ∀ k, ∃ a, Moves Ω (fun v => (v.1,v.2+t k*v.1)) a)
    (hl : ∀ k, ∃ a, Moves Ω (fun v => (v.1+t k*v.2,v.2)) a) :
    ∃ R, Regular R ∧ ∀ u a, Moves Ω u a → Surjective u → ∀ v, R v - R (u v) = a v := by
  obtain ⟨j,hj,f,hf,hn⟩ := first_relation hd h
  obtain ⟨m,hx,hy⟩ := leading_powers ht
    (S := leads Ω (j+1)) (fun _ hg k => leads_move (hu k).choose_spec hg)
    (fun _ hg k => leads_move (hl k).choose_spec hg) leads_regular hf hn
  exact hj.correction hx hy

end Monodromy
end MockCoefficients
