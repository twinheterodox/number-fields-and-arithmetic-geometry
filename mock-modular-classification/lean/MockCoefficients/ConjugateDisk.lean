module

public import MockCoefficients.PrimitiveGrowth
public import MockCoefficients.ZeroShadow

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Arithmetic

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open UpperHalfPlane ModularForm CongruenceSubgroup MatrixGroups LaurentSeries
open scoped Classical ModularForm Modular Manifold
open Arcs
variable {N : ℕ} [NeZero N] {k : ℤ} {f g : ℍ → ℂ}


open Jet Coordinates
variable {w M d : ℕ} {F : ℂ → ℂ} {a : ℕ → ℂ}

theorem param_widen (w : ℕ) (hm : 0 < M) (z : ℍ) :
    Function.Periodic.qParam (↑(w*M:ℕ)) z ^ M = Function.Periodic.qParam w z := by
  rw [Function.Periodic.qParam,Function.Periodic.qParam,← Complex.exp_nat_mul,
    Nat.cast_mul,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_natCast,
    div_mul_eq_div_div]
  have hm' : (M:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [mul_div_cancel₀ _ hm']

theorem conjugate_coeffs [NeZero w] [NeZero (w*M)] (hm : 0 < M)
    (h : Weak (w*M) k (restrictH F)) (he : FourierAt w d F a)
    (σ : ℂ ≃+* ℂ) (z : ℍ) :
    Summable (fun n => σ (a n) * Function.Periodic.qParam w z ^ n) := by
  obtain ⟨g,hg⟩ := h.exists_conjugate σ
  obtain ⟨e,hd⟩ := clear_weak hg.right
  have hc := hd (M*d+e) (Nat.le_add_left _ _)
  have hl := hasSum_qExpansion hc.width hc.per hc.hol hc.bdd z
  have hi : Function.Injective fun n : ℕ => M*n+e := fun i j hij =>
    Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel hij)
  have heq (n : ℕ) : entry (↑(w*M:ℕ)) (M*d+e) g (M*n+e) = σ (a n) := by
    rw [entry_rows hc,show ((↑(M*n+e:ℕ):ℤ) - ↑(M*d+e:ℕ)) =
      (M:ℤ)*((n:ℤ)-d) by push_cast; ring]
    have hw := expand_width hm he.expansion ((n:ℤ)-d)
    rw [← entry_rows he.expansion,he.coeff] at hw
    rw [← hw,rows,rows,← hg.infinity,auto_coeff]
  apply (summable_mul_right_iff (pow_ne_zero e (Function.Periodic.qParam_ne_zero z))).mp
  refine (hl.summable.comp_injective hi).congr (fun n => ?_)
  change entry (↑(w*M:ℕ)) (M*d+e) g (M*n+e) * Function.Periodic.qParam (↑(w*M:ℕ)) z ^ (M*n+e) =
    σ (a n) * Function.Periodic.qParam w z ^ n * _
  rw [heq,pow_add,pow_mul,param_widen w hm,mul_assoc]

end Arithmetic
end MockCoefficients
