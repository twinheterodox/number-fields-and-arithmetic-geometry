module

public import MockCoefficients.FrameDerivative
public import MockCoefficients.WronskianThetaGrowth

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Arcs Jet Wronskian UpperHalfPlane
open scoped Matrix MatrixGroups Modular ModularForm
variable {a b : ℕ} {f g : ℂ → ℂ}

structure Growth (b : ℕ) (f : ℂ → ℂ) : Prop where
  holo : AnalyticOnNhd ℂ f upper
  bound : ∀ (p : Change) (t : ℝ), (b:ℝ) < t →
    OnStrips (-t) (fun z => f (p • z : ℍ))

theorem Growth.raise (h : Growth a f) (he : a ≤ b) : Growth b f :=
  ⟨h.holo,fun p t ht => h.bound p t ((Nat.cast_le.mpr he).trans_lt ht)⟩

theorem growth_const (c : ℂ) : Growth 0 (fun _ => c) :=
  ⟨fun _ _ => analyticAt_const,fun _ t ht => slow_const c _ (by simpa using ht)⟩

theorem Growth.add (h : Growth a f) (h' : Growth a g) : Growth a (fun z => f z + g z) :=
  ⟨fun _ hz => (h.holo _ hz).add (h'.holo _ hz),
    fun p t ht => (h.bound p t ht).add (h'.bound p t ht)⟩

theorem Growth.scale (h : Growth a f) (c : ℂ) : Growth a (fun z => c * f z) :=
  ⟨fun _ hz => analyticAt_const.mul (h.holo _ hz),
    fun p t ht => (h.bound p t ht).scale c⟩

theorem Growth.sub (h : Growth a f) (h' : Growth a g) : Growth a (fun z => f z - g z) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add (h'.scale (-1))

theorem Growth.mul (h : Growth a f) (h' : Growth b g) : Growth (a+b) (fun z => f z * g z) := by
  refine ⟨fun _ hz => (h.holo _ hz).mul (h'.holo _ hz),fun p t ht => ?_⟩
  rw [Nat.cast_add] at ht
  obtain ⟨x,hx,hx'⟩ := exists_between (show (a:ℝ) < t-b by linarith)
  exact ((h.bound p x hx).mul (h'.bound p (t-x) (by linarith))).weaken (by linarith)

theorem Growth.pow (h : Growth a f) (n : ℕ) : Growth (a*n) (fun z => f z^n) := by
  induction n with
  | zero => simpa using growth_const 1
  | succ n ih =>
    simp only [pow_succ,Nat.mul_succ]
    exact ih.mul h

theorem Growth.deriv (h : Growth a f) : Growth a (deriv f) := by
  refine ⟨fun z hz => (h.holo z hz).deriv,fun p t ht => ?_⟩
  obtain ⟨x,hx,hx'⟩ := exists_between ht
  have he : OnStrips (-x) (restrictH (f ∘ mob p)) := by
    have h' : restrictH (f ∘ mob p) = fun z => f (p • z : ℍ) := by
      funext z
      simp only [restrictH,Function.comp_apply,mob_eq]
    rw [h']
    exact h.bound p x hx
  have hd := (he.deriv (shift_analytic h.holo p)).mul
    ((slow_den p).pow 2 (x-t) (by linarith))
  have hh (u : ℂ) (hu : u ∈ upper) := (h.holo u hu).differentiableAt
  simpa only [restrictH,shifted_deriv hh,mul_assoc,inv_mul_cancel₀
    (pow_ne_zero 2 (den_ne p _)),mul_one,show -x+(x-t) = -t by ring] using hd

theorem Growth.delta (h : Growth a f) (w : ℕ) : Growth a (FrameSpan.delta w f) :=
  h.deriv.scale (slope w)

end FrameSpan
end MockCoefficients
