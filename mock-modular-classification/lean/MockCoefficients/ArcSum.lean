module

public import MockCoefficients.PolarFunctional
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


namespace Arcs
open Filter
open scoped Topology
variable {m q : ℕ} {z C : Fin m → ℂ}

theorem periodic {u : ℂ} (hu : u^q = 1) {n r : ℕ} (h : n ≡ r [MOD q]) :
    u^n = u^r := by
  have e : n % orderOf u = r % orderOf u := h.of_dvd (orderOf_dvd_of_pow_eq_one hu)
  exact (pow_mod_orderOf u n).symm.trans ((congrArg (fun i : ℕ => u^i) e).trans
    (pow_mod_orderOf u r))

theorem noncancel (hz : Injective z) (hC : C ≠ 0) :
    ∃ r : ℕ, ∑ j, C j * z j ^ r ≠ 0 := by
  by_contra! h
  exact hC (Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hz fun i => h i)

/-- The dominant cusps need not contribute with the same phase. A single
progression suffices to avoid exact cancellation of the leading terms. -/
theorem nonvanishing {a scale err : ℕ → ℂ} {B : Fin m → ℕ → ℂ}
    (hz : Injective z) (hq : 0 < q) (hu : ∀ j, z j ^ q = 1) (hC : C ≠ 0)
    (hB : ∀ j, Tendsto (B j) atTop (𝓝 (C j))) (he : Tendsto err atTop (𝓝 0))
    (ha : ∀ᶠ n in atTop, scale n * a n = (∑ j, B j n * z j ^ n) + err n) :
    ∃ q r : ℕ, 0 < q ∧ ∀ᶠ n in atTop, n ≡ r [MOD q] → a n ≠ 0 := by
  obtain ⟨r,hr⟩ := noncancel hz hC
  have ht : Tendsto (fun n => (∑ j, B j n * z j ^ r) + err n)
      atTop (𝓝 ((∑ j, C j * z j ^ r) + 0)) :=
    (tendsto_finsetSum _ fun j _ => (hB j).mul_const _).add he
  refine ⟨q,r,hq,?_⟩
  filter_upwards [ha,ht.eventually_ne (by simpa using hr)] with n hn he'
  intro h h0
  simp only [fun j => periodic (hu j) h,h0,mul_zero] at hn
  exact he' hn.symm

end Arcs

end MockCoefficients
