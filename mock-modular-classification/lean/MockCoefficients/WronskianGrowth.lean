module

public import MockCoefficients.WronskianMultiplicity

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Arcs Jet UpperHalfPlane Filter Asymptotics
variable {x y : ℝ} {F G : ℍ → ℂ}

def slab (R : ℝ) := atImInfty ⊓ principal {z : ℍ | |z.re| ≤ R}

theorem strips_iff : OnStrips x F ↔ ∀ R, Decay (slab R) x F := by
  simp only [OnStrips,Decay,isBigO_iff,slab,eventually_inf_principal,
    Set.mem_ofPred_eq,rate,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  simp only [Filter.Eventually,atImInfty_mem,Set.mem_ofPred_eq]

theorem OnStrips.weaken (h : OnStrips x F) (hy : y ≤ x) : OnStrips y F :=
  strips_iff.mpr fun R => (strips_iff.mp h R).weaken hy

theorem OnStrips.mul (h : OnStrips x F) (h' : OnStrips y G) :
    OnStrips (x+y) (fun z => F z * G z) :=
  strips_iff.mpr fun R => (strips_iff.mp h R).mul (strips_iff.mp h' R)

theorem OnStrips.add (h : OnStrips x F) (h' : OnStrips x G) :
    OnStrips x (fun z => F z + G z) :=
  strips_iff.mpr fun R => (strips_iff.mp h R).add (strips_iff.mp h' R)

theorem OnStrips.power (h : OnStrips x F) (n : ℕ) :
    OnStrips (n*x) (fun z => F z ^ n) :=
  strips_iff.mpr fun R => (strips_iff.mp h R).power n

theorem OnStrips.scale (h : OnStrips x F) (c : ℂ) :
    OnStrips x (fun z => c * F z) :=
  strips_iff.mpr fun R => IsBigO.const_mul_left (strips_iff.mp h R) _

theorem strips_sum {ι : Type} (u : Finset ι) (f : ι → ℍ → ℂ)
    (h : ∀ i, OnStrips x (f i)) :
    OnStrips x (fun z => ∑ i ∈ u, f i z) :=
  strips_iff.mpr fun R => decay_sum u f (fun i => strips_iff.mp (h i) R)

theorem OnStrips.dom (h : OnStrips x F) (hle : ∀ z : ℍ, 1 ≤ z.im → ‖G z‖ ≤ ‖F z‖) :
    OnStrips x G := by
  intro R
  obtain ⟨C,A,hA⟩ := h R
  exact ⟨C,max 1 A,fun z hz hr =>
    (hle z ((le_max_left _ _).trans hz)).trans (hA z ((le_max_right _ _).trans hz) hr)⟩

def Slow (F : ℍ → ℂ) := ∀ x : ℝ, x < 0 → OnStrips x F

theorem Slow.add (h : Slow F) (h' : Slow G) : Slow (fun z => F z + G z) :=
  fun x hx => (h x hx).add (h' x hx)

theorem Slow.scale (h : Slow F) (c : ℂ) : Slow (fun z => c * F z) :=
  fun x hx => (h x hx).scale c

theorem Slow.sub (h : Slow F) (h' : Slow G) : Slow (fun z => F z - G z) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add (h'.scale (-1))

theorem Slow.mul (h : Slow F) (h' : Slow G) : Slow (fun z => F z * G z) := by
  intro x hx
  have hx' : x/2 < 0 := by linarith
  simpa only [add_halves] using (h _ hx').mul (h' _ hx')

theorem slow_bounded (h : OnStrips 0 F) : Slow F := fun _ hx => h.weaken hx.le

theorem slow_const (c : ℂ) : Slow (fun _ => c) := by
  apply slow_bounded
  exact fun _ => ⟨‖c‖,0,fun _ _ _ => by simp [rate]⟩

theorem Slow.pow (h : Slow F) (n : ℕ) : Slow (fun z => F z ^ n) := by
  induction n with
  | zero => simpa using slow_const 1
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul h

end Wronskian
end MockCoefficients
