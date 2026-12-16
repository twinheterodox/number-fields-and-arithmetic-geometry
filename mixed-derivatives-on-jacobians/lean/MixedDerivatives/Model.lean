module

public import MixedDerivatives.Operators
public import MixedDerivatives.Returned
public import MixedDerivatives.Tower
public import MixedDerivatives.Starting

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset

open Jet
variable {R K : Type} [CommRing R] [Field K] {p N l g : ℕ}
    {r : Reduction R K p} {x z : Fin g → R} {s : ℕ → ℕ} {F : Fields R}

namespace Jet.Reduction
variable (r)

theorem stable (D : Derivation ℤ R R) (u : R) (hu : r.map u = 0) : r.map (D u) = 0 := by
  obtain ⟨w,rfl⟩ := (r.kernel u).mp hu
  rw [r.kernel,← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]
  exact dvd_mul_right ..

def reduce (D : Derivation ℤ R R) : Derivation ℤ K K :=
  Derivation.liftOfSurjective (f:=r.map.toIntAlgHom) r.onto (d:=D) (r.stable D)

theorem reduce_map (D : Derivation ℤ R R) (u : R) :
    r.reduce D (r.map u) = r.map (D u) :=
  Derivation.liftOfSurjective_apply (f:=r.map.toIntAlgHom) r.onto (d:=D) (r.stable D) u

theorem iterate_map (D : Derivation ℤ R R) (k : ℕ) (u : R) :
    (r.reduce D)^[k] (r.map u) = r.map (D^[k] u) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,reduce_map,Function.iterate_succ_apply']

theorem reduced_dual {a : ℕ} {D : Derivation ℤ R R} (h : dualAt N a x z D) :
    dual N a (r.map ∘ x) (r.map ∘ z) (r.reduce D) := by
  intro i hi hi'
  simpa only [traceForm,Function.comp_apply,r.reduce_map,map_sum,map_mul,map_pow,
    apply_ite r.map,map_one,map_zero] using congrArg r.map (h i hi hi')
end Jet.Reduction

structure Shape (p N l : ℕ) (s : ℕ → ℕ) : Prop where
  prime : p.Prime
  odd : Odd p
  large : N < p
  positive : ∀ i ≤ l+1, 1 ≤ s i
  hol : ∀ i ≤ l, 2*s i < N
  pole : N < 2*s (l+1)
  bound : s (l+1) < N
  next : ∀ i ≤ l, s (i+1) ≡ p * s i [MOD N]
  close : s 0 ≡ p * s (l+1) [MOD N]

structure Model (N l : ℕ) (r : Reduction R K p) (x z : Fin g → R) (s : ℕ → ℕ)
    (F : Fields R) : Prop extends Shape p N l s where
  size : N = 2*g+1
  localUnits : ∀ a : ℕ, ¬p ∣ a → IsUnit (a:R)
  points : Function.Injective (r.map ∘ x)
  curve : ∀ t, z t^2*(x t^N-1) = 1
  coordinates : ∀ E : Derivation ℤ K K, (∀ t, E (r.map (x t)) = 0) → E = 0
  basis : ∀ i ≤ l, dualAt N (s i) x z (F.field i)

theorem Model.tower (m : Model N l r x z s F) :
    Tower p N l (r.map ∘ x) (r.map ∘ z) s (r.reduce ∘ F.field) :=
  ⟨⟨m.size,m.points,curve_map r.map m.curve,m.coordinates⟩,m.prime,m.odd,m.large,
    m.positive,m.hol,m.pole,m.bound,m.next,fun i hi => r.reduced_dual (m.basis i hi)⟩

def weights (p N : ℕ) (s : ℕ → ℕ) (i : ℕ) := (coeff p N (s (i+1)) (s i)).val

def back (p N l : ℕ) (s : ℕ → ℕ) := (returnUnit p N (s 0) (s l)).val

theorem weights_cast (K : Type) [Field K] (p N : ℕ) [CharP K p] [NeZero p] (s : ℕ → ℕ)
    (i : ℕ) : (weights p N s i : K) = hwt K p N s i := by
  rw [weights,hwt,← map_natCast (ZMod.castHom (dvd_refl p) K), ZMod.natCast_zmod_val]

theorem back_cast (K : Type) [Field K] (p N l : ℕ) [CharP K p] [NeZero p] (s : ℕ → ℕ) :
    (back p N l s : K) = ZMod.castHom (dvd_refl p) K (returnUnit p N (s 0) (s l)) := by
  rw [back,← map_natCast (ZMod.castHom (dvd_refl p) K), ZMod.natCast_zmod_val]
end MixedDerivatives
