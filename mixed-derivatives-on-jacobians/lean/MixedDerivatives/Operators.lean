module

public import MixedDerivatives.Commutators
public import Mathlib.Algebra.Ring.Subring.Basic

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset

variable {R : Type} [CommRing R]

structure Fields (R : Type) [CommRing R] where
  field : ℕ → Derivation ℤ R R
  comm : ∀ i j, Function.Commute (field i) (field j)

namespace Fields
variable (F : Fields R)

def source : Set (Module.End ℤ R) := Set.range (fun i => (F.field i).toLinearMap)

def ops : Subring (Module.End ℤ R) := Subring.centralizer (Subring.centralizer F.source)

theorem pairwise : F.source.Pairwise Commute := by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
  exact LinearMap.ext (F.comm i j)

instance : IsMulCommutative F.ops :=
  .of_setLike_mul_comm fun _ h₁ _ h₂ ↦
    Set.centralizer_centralizer_comm_of_comm F.pairwise _ h₁ _ h₂

def op (i : ℕ) : F.ops :=
  ⟨(F.field i).toLinearMap, Subring.closure_le_centralizer_centralizer F.source (Subring.subset_closure ⟨i,rfl⟩)⟩

def act (x : R) : F.ops →+ R where
  toFun u := u.val x
  map_zero' := rfl
  map_add' _ _ := rfl

theorem act_mul (x : R) (u v : F.ops) : F.act x (u*v) = F.act (F.act x v) u := rfl

theorem act_op (x : R) (i : ℕ) : F.act x (F.op i) = F.field i x := rfl

theorem act_pow (x : R) (i k : ℕ) : F.act x (F.op i ^ k) = (F.field i)^[k] x := by
  induction k with
  | zero => rw [pow_zero]; rfl
  | succ k ih => rw [pow_succ',act_mul,act_op,ih,Function.iterate_succ_apply']

theorem act_nat (x : R) (n : ℕ) (u : F.ops) : F.act x (n*u) = n * F.act x u := by
  rw [← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]

theorem act_scale (x : R) (n : ℕ) (u : F.ops) : F.act (n*x) u = n * F.act x u := by
  change u.val _ = n * u.val x
  rw [← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]

theorem op_ext {u v : F.ops} (h : ∀ x, F.act x u = F.act x v) : u = v :=
  Subtype.ext (LinearMap.ext h)

variable [IsDomain R] [CharZero R]

theorem saturated (u : F.ops) {n : ℕ} (hn : n ≠ 0)
    (h : ∀ x, (n:R) ∣ F.act x u) : ∃ w : F.ops, u = n*w := by
  choose f hf using h
  have h0 : (n:R) ≠ 0 := Nat.cast_ne_zero.mpr hn
  let g : R →+ R := {
    toFun := f
    map_zero' := by
      apply mul_left_cancel₀ h0
      rw [← hf,mul_zero]
      exact map_zero u.val
    map_add' := by
      intro x y
      apply mul_left_cancel₀ h0
      rw [← hf,mul_add,← hf,← hf]
      exact map_add u.val x y }
  have hg : g.toIntLinearMap ∈ F.ops := by
    intro v hv
    have hz := u.property v hv
    apply LinearMap.ext
    intro x
    change v (f x) = f (v x)
    apply mul_left_cancel₀ h0
    rw [← nsmul_eq_mul,← map_nsmul,nsmul_eq_mul,← hf,← hf]
    exact DFunLike.congr_fun hz x
  refine ⟨⟨g.toIntLinearMap,hg⟩,F.op_ext fun x => ?_⟩
  rw [F.act_nat]
  exact hf x

end Fields
end MixedDerivatives
