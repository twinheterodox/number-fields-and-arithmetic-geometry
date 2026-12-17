module

public import MockCoefficients.RowInterpolation

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Monodromy
open Polynomial Finset Function
open scoped Classical

variable {f g : Row → ℂ}

def BoundedFamily (p : Row → ℂ[X]) := ∃ m : ℕ, ∀ v, (p v).natDegree ≤ m

theorem Regular.substitute (hf : Regular f) {p q : Row → ℂ[X]}
    (hp : BoundedFamily p) (hq : BoundedFamily q) :
    ∃ a : Row → ℂ[X], BoundedFamily a ∧
      ∀ v t, (a v).eval t = f ((p v).eval t,(q v).eval t) := by
  induction hf with
  | scalar c => exact ⟨fun _ => C c,⟨0,fun _ => by simp⟩,fun _ _ => eval_C⟩
  | fst => exact ⟨p,hp,fun _ _ => rfl⟩
  | snd => exact ⟨q,hq,fun _ _ => rfl⟩
  | add _ _ ih ig =>
    obtain ⟨a,⟨m,ha⟩,ea⟩ := ih
    obtain ⟨b,⟨n,hb⟩,eb⟩ := ig
    exact ⟨fun v => a v + b v,⟨max m n,fun v => natDegree_add_le_of_le (ha v) (hb v)⟩,
      fun v t => by rw [eval_add,ea,eb]⟩
  | mul _ _ ih ig =>
    obtain ⟨a,⟨m,ha⟩,ea⟩ := ih
    obtain ⟨b,⟨n,hb⟩,eb⟩ := ig
    exact ⟨fun v => a v * b v,⟨m+n,fun v => natDegree_mul_le_of_le (ha v) (hb v)⟩,
      fun v t => by rw [eval_mul,ea,eb]⟩

theorem Regular.cancel (hf : Regular f) (hg : Regular g) {u : Row} (hu : f u ≠ 0)
    (h : ∀ v, f v * g v = 0) (v : Row) : g v = 0 := by
  let p := C u.1 + C (v.1-u.1) * X
  let q := C u.2 + C (v.2-u.2) * X
  obtain ⟨a,ha⟩ := hf.curve p q
  obtain ⟨b,hb⟩ := hg.curve p q
  have hab : a*b = 0 := by
    apply zero_on_sequence _ (Nat.cast_injective (R := ℂ))
    intro i
    rw [eval_mul,ha,hb,h]
  have ha0 : a ≠ 0 := by
    intro h0
    apply hu
    simpa [p,q,h0] using (ha 0).symm
  have hb0 := (mul_eq_zero.mp hab).resolve_left ha0
  simpa [p,q,hb0] using (hb 1).symm

theorem Regular.second (hf : Regular f) :
    ∃ p : ℂ → ℂ[X], (∃ m : ℕ, ∀ x, (p x).natDegree ≤ m) ∧
      ∀ x y, (p x).eval y = f (x,y) := by
  obtain ⟨a,⟨m,ha⟩,ea⟩ := hf.substitute (p := fun v => C v.1) (q := fun _ => X)
    ⟨0,fun _ => by simp⟩ ⟨1,fun _ => by simp⟩
  exact ⟨fun x => a (x,0),⟨m,fun x => ha (x,0)⟩,fun x y => by simpa using ea (x,0) y⟩

theorem Regular.swap (hf : Regular f) : Regular fun v => f (v.2,v.1) :=
  hf.comp (u := fun v => (v.2,v.1)) .snd .fst

theorem taylor_top {p : ℂ[X]} {m : ℕ} (hp : p.natDegree ≤ m) (y : ℂ) :
    (taylor y p).coeff m = p.coeff m := by
  rcases hp.eq_or_lt with e|e
  · rw [← e,coeff_taylor_natDegree,coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt e,coeff_eq_zero_of_natDegree_lt]
    rwa [natDegree_taylor]

end Monodromy
end MockCoefficients
