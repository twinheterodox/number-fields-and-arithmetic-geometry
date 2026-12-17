module

public import MockCoefficients.AwayIndependent

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Eigenforms
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
open Finset Filter UpperHalfPlane
open scoped Classical ComplexConjugate ModularForm Modular
variable {r M N : ℕ}

/-- A primitive constituent with its allowed degeneracy at level N. -/
structure Copy (r N : ℕ) where
  f : Weight.Newform r
  d : ℕ
  dvd : f.level * d ∣ N

namespace Copy

theorem ext {i j : Copy r N} (hf : i.f = j.f) (hd : i.d = j.d) : i = j := by
  cases i
  cases j
  congr

def bar (i : Copy r N) : Copy r N :=
  ⟨i.f.bar,i.d,by rw [i.f.bar_level]; exact i.dvd⟩

theorem bar_bar (i : Copy r N) : i.bar.bar = i := ext i.f.bar_bar rfl

def barEquiv (r N : ℕ) : Copy r N ≃ Copy r N := ⟨bar,bar,bar_bar,bar_bar⟩

variable [NeZero N] (i : Copy r N)

omit [NeZero N] in
theorem divides : i.d ∣ N := (dvd_mul_left _ _).trans i.dvd

theorem pos : 0 < i.d := Nat.pos_of_dvd_of_pos i.divides (NeZero.pos _)

def liftForm : Forms r N :=
  ((i.d:ℂ)^(wt r - 1))⁻¹ • (degenerate_level (NeZero.pos N) i.dvd i.f.form).choose

theorem factor_ne : (i.d:ℂ)^(wt r - 1) ≠ 0 :=
  zpow_ne_zero _ (by exact_mod_cast i.pos.ne')

theorem lift_eq : (i.liftForm : ℍ → ℂ) =
    ((i.d:ℂ)^(wt r - 1))⁻¹ • degenerate r i.d i.f := by
  exact congrArg (fun g : ℍ → ℂ => ((i.d:ℂ)^(wt r - 1))⁻¹ • g)
    (degenerate_level (NeZero.pos N) i.dvd i.f.form).choose_spec

theorem eval (z : ℍ) : i.liftForm z = i.f (toReal (Vmat i.d) • z) := by
  rw [i.lift_eq,Pi.smul_apply,smul_eq_mul,degenerate,slash_V i.pos,mul_comm _ ((i.d:ℂ)^_),
    inv_mul_cancel_left₀ i.factor_ne]

theorem fourier (n : ℕ) :
    coeff i.liftForm n = if i.d ∣ n then i.f.a (n/i.d) else 0 := by
  have h := (hasQ i.liftForm)
  rw [i.lift_eq,degenerate] at h ⊢
  exact (h.unique (((hasQ i.f.form).slash_Vmat (wt r) i.pos).smul _) one_pos n).trans
    (inv_mul_cancel_left₀ i.factor_ne _)

theorem algebraic (n : ℕ) : IsAlgebraic ℚ (coeff i.liftForm n) := by
  rw [i.fourier]
  split
  · exact mem_algebraicClosure_iff.mp (Weight.Theory.assemblyStep.algebraic i.f (n/i.d))
  exact isAlgebraic_zero

/-- Restricting a vanishing relation to indices d*n with n prime to the
level separates the shifts by induction on d. -/
theorem detect {s : Finset (Copy r N)} {c : Copy r N → ℂ}
    (h : ∀ n, ∑ j ∈ s, c j * coeff j.liftForm n = 0) (hi : i ∈ s) : c i = 0 := by
  suffices ∀ d, ∀ j ∈ s, j.d = d → c j = 0 from this _ i hi rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro j hj hd
    have hp : 0 < d := hd ▸ j.pos
    let t := s.filter (fun k => k.d = d)
    have ht : j ∈ t := mem_filter.mpr ⟨hj,hd⟩
    have hf : Set.InjOn (fun k : Copy r N => k.f) ↑t := by
      intro x hx y hy he
      exact ext he ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    apply away_independent ht _ hf c (NeZero.pos N)
    intro n hn hc
    refine Eq.trans ?_ (h (d*n))
    have hv : ∑ k ∈ t, c k * coeff k.liftForm (d*n) =
        ∑ k ∈ s, c k * coeff k.liftForm (d*n) := by
      apply sum_subset (filter_subset _ _)
      intro k hk hk'
      rw [k.fourier]
      split
      next e =>
        have hdvd := ((hc.symm.of_dvd_left k.divides).dvd_mul_right).mp e
        have hne : k.d ≠ d := fun eq => hk' (mem_filter.mpr ⟨hk,eq⟩)
        rw [ih _ (lt_of_le_of_ne (Nat.le_of_dvd hp hdvd) hne) k hk rfl, zero_mul]
      exact mul_zero _
    refine Eq.trans ?_ hv
    refine sum_congr rfl fun k hk => ?_
    rw [k.fourier, (mem_filter.mp hk).2, ite_eq_left (dvd_mul_right ..), Nat.mul_div_cancel_left _ hp]

theorem independent (r N : ℕ) [NeZero N] :
    LinearIndependent ℂ (fun i : Copy r N => i.liftForm) := by
  rw [linearIndependent_iff']
  intro s c he i hi
  apply i.detect (c := c) _ hi
  intro n
  simpa only [map_sum,map_smul,smul_eq_mul,coeffLinear_apply,map_zero] using
    congrArg (coeffLinear r N n) he

end Copy

end Eigenforms
end MockCoefficients
