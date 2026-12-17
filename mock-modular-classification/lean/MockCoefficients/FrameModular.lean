module

public import MockCoefficients.FrameGrowth

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Arcs Jet Wronskian Monodromy UpperHalfPlane CongruenceSubgroup
open scoped Matrix MatrixGroups Modular ModularForm
variable {Γ : Subgroup Change} {a b k l : ℕ} {f g : ℂ → ℂ}

structure Scalar (Γ : Subgroup Change) (k b : ℕ) (f : ℂ → ℂ) : Prop extends Growth b f where
  transform : ∀ p ∈ Γ, ∀ z : ℍ, f (p • z : ℍ) = den p z ^ k * f z

theorem scalar_of (hg : Growth b f) (hi : Invariant Γ k f) : Scalar Γ k b f := by
  refine ⟨hg,fun p hp z => ?_⟩
  have he := congrFun (hi p hp) z
  rw [ModularForm.SL_slash_apply,zpow_neg,zpow_natCast,← div_eq_mul_inv,← den_eq] at he
  rw [mul_comm]
  exact (div_eq_iff (pow_ne_zero _ (den_ne p z))).mp he

theorem Scalar.invariant (h : Scalar Γ k b f) : Invariant Γ k f := by
  intro p hp
  funext z
  rw [ModularForm.SL_slash_apply,zpow_neg,zpow_natCast,← den_eq,restrictH,restrictH,
    h.transform p hp,mul_comm _ (f z),mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (den_ne p z)),
    mul_one]

theorem Scalar.raise (h : Scalar Γ k a f) (hab : a ≤ b) : Scalar Γ k b f :=
  ⟨h.toGrowth.raise hab,h.transform⟩

theorem Scalar.narrow (h : Scalar Γ k a f) {Δ : Subgroup Change} (he : Δ ≤ Γ) :
    Scalar Δ k a f := ⟨h.toGrowth,fun p hp => h.transform p (he hp)⟩

theorem scalar_const (Γ : Subgroup Change) (c : ℂ) : Scalar Γ 0 0 (fun _ => c) :=
  ⟨growth_const c,fun _ _ _ => by simp⟩

theorem scalar_zero (Γ : Subgroup Change) (k b : ℕ) : Scalar Γ k b (fun _ => 0) :=
  ⟨(growth_const 0).raise (Nat.zero_le _),fun _ _ _ => by simp⟩

theorem Scalar.add (h : Scalar Γ k b f) (h' : Scalar Γ k b g) :
    Scalar Γ k b (fun z => f z + g z) := by
  refine ⟨h.toGrowth.add h'.toGrowth,fun p hp z => ?_⟩
  rw [h.transform p hp,h'.transform p hp,mul_add]

theorem Scalar.scale (h : Scalar Γ k b f) (c : ℂ) :
    Scalar Γ k b (fun z => c * f z) := by
  refine ⟨h.toGrowth.scale c,fun p hp z => ?_⟩
  rw [h.transform p hp,mul_left_comm]

theorem Scalar.sub (h : Scalar Γ k b f) (h' : Scalar Γ k b g) :
    Scalar Γ k b (fun z => f z - g z) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add (h'.scale (-1))

theorem Scalar.mul (h : Scalar Γ k a f) (h' : Scalar Γ l b g) :
    Scalar Γ (k+l) (a+b) (fun z => f z * g z) := by
  refine ⟨h.toGrowth.mul h'.toGrowth,fun p hp z => ?_⟩
  rw [h.transform p hp,h'.transform p hp,pow_add,mul_mul_mul_comm]

theorem Scalar.pow (h : Scalar Γ k a f) (n : ℕ) :
    Scalar Γ (k*n) (a*n) (fun z => f z ^ n) := by
  refine ⟨h.toGrowth.pow n,fun p hp z => ?_⟩
  rw [h.transform p hp,pow_mul,mul_pow]

end FrameSpan
end MockCoefficients
