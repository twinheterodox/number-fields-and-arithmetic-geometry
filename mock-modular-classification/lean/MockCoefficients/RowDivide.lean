module

public import MockCoefficients.RowCurves

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Monodromy
open Polynomial Finset Function
open scoped Classical

variable {f g : Row → ℂ}

theorem Regular.split_first (hf : Regular f) :
    ∃ a : Row → ℂ, Regular a ∧ ∀ v, f v = f (0,v.2) + v.1 * a v := by
  induction hf with
  | scalar c => exact ⟨_,.scalar 0,fun v => by simp⟩
  | fst => exact ⟨_,.scalar 1,fun v => by simp⟩
  | snd => exact ⟨_,.scalar 0,fun v => by simp⟩
  | add _ _ ih ig =>
    obtain ⟨a,ha,ea⟩ := ih
    obtain ⟨b,hb,eb⟩ := ig
    refine ⟨_,ha.add hb,fun v => ?_⟩
    dsimp only
    rw [ea v,eb v]
    ring
  | @mul p q hp hq ih ig =>
    obtain ⟨a,ha,ea⟩ := ih
    obtain ⟨b,hb,eb⟩ := ig
    have h0 := hp.comp (u := fun v => (0,v.2)) (.scalar 0) .snd
    refine ⟨_,(ha.mul hq).add (h0.mul hb),fun v => ?_⟩
    dsimp only
    rw [ea v,eb v]
    ring

theorem regular_quotient (hf : Regular f) (hg : Regular g) {m n : ℕ}
    (h : ∀ v, v.2 ^ n * f v = v.1 ^ m * g v) :
    ∃ a : Row → ℂ, Regular a ∧ ∀ v, f v = v.1 ^ m * a v := by
  induction m generalizing f with
  | zero => exact ⟨f,hf,fun v => by simp⟩
  | succ m ih =>
    obtain ⟨a,ha,ea⟩ := hf.split_first
    have h0 : ∀ v : Row, f (0,v.2) = 0 := by
      apply (Regular.snd.pow n).cancel (hf.comp (u := fun v => (0,v.2)) (.scalar 0) .snd)
        (u := (0,1)) (by simp)
      intro v
      simpa using h (0,v.2)
    have he (v : Row) : f v = v.1 * a v := by rw [ea v,h0,zero_add]
    have hh : ∀ v : Row, v.2 ^ n * a v = v.1 ^ m * g v := by
      have e := Regular.fst.cancel
        (((Regular.snd.pow n).mul ha).sub ((Regular.fst.pow m).mul hg))
        (u := (1,0)) (by simp)
      simp only [sub_eq_zero] at e
      apply e
      intro v
      have hh := h v
      rw [he,pow_succ] at hh
      rw [mul_sub,sub_eq_zero]
      simpa only [mul_assoc,mul_left_comm,mul_comm] using hh
    obtain ⟨b,hb,eb⟩ := ih ha hh
    refine ⟨b,hb,fun v => ?_⟩
    rw [he,eb,pow_succ]
    ring

end Monodromy
end MockCoefficients
