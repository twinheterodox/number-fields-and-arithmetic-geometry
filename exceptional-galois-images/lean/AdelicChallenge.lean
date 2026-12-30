module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.Group
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.NumberTheory.NumberField.ExistsRamified
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.Normal.Closure

-- Match Lake's instance search depth when compiled directly.
set_option maxSynthPendingDepth 3
@[expose] public section
noncomputable section

namespace Adelic
inductive Kind
| gTwo
| eEight
deriving DecidableEq
instance : Fintype Kind := ⟨{.gTwo,.eEight},by intro k; cases k <;> simp⟩
structure Place where
  kind : Kind
  p : ℕ
  prime : p.Prime
deriving DecidableEq
def Kind.positiveRoots : Kind → ℕ
  | .gTwo => 6
  | .eEight => 120

/-- Half of each fundamental degree. -/
def Kind.halves : Kind → List ℕ
  | .gTwo => [1,3]
  | .eEight => [1,4,6,7,9,10,12,15]
def factors (p : ℕ) : List ℕ → ℕ
  | [] => 1
  | d :: ds => (p ^ (d+d) - 1) * factors p ds
def splitOrder (k : Kind) (p : ℕ) := p ^ k.positiveRoots * factors p k.halves
def Kind.rank : Kind → ℕ
  | .gTwo => 2
  | .eEight => 8
def Kind.half : Kind → ℕ
  | .gTwo => 3
  | .eEight => 29
def Kind.degree : Kind → ℕ
  | .gTwo => 7
  | .eEight => 248
def Kind.dim : Kind → ℕ
  | .gTwo => 14
  | .eEight => 248

inductive Branch
| zero
| infty
| one
deriving DecidableEq
instance : Fintype Branch := ⟨{.zero,.infty,.one},by intro i; cases i <;> simp⟩
def ht (x : ℚ) : ℕ := max x.num.natAbs x.den
def entry (x : ℚ) : Branch → ℤ
  | .zero => x.num
  | .infty => x.den
  | .one => x.num - x.den
def size (x : ℚ) (i : Branch) : ℕ := (entry x i).natAbs
def Valid (x : ℚ) : Prop := ∀ i, 0 < size x i
end Adelic
namespace Adelic

/-- Heights use binary length as a slowly growing square-divisor threshold. -/
def bits (N : ℕ) := Nat.log 2 N + 1
end Adelic
namespace Adelic
variable {Γ F : Type} [Group Γ] [Group F]
def measurement (D : Subgroup F) : ℕ × ℕ :=
  (Nat.card D,Nat.card (Subgroup.centralizer (D : Set F)))
end Adelic
namespace Adelic
open Finset Filter
variable {α : Type}
def Estimate (k : ℕ) (A : ℕ → Set α) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, (A N).Finite ∧
    ((A N).ncard : ℝ) ≤ C * (N : ℝ)^k / Real.log N
def ratMiss (Q : Set ℚ) (N : ℕ) : Set ℚ := {x | Valid x ∧ ht x ≤ N ∧ x ∉ Q}
def natMiss (X : Set ℕ) (N : ℕ) : Set ℕ := {n | 0 < n ∧ n ≤ N ∧ n ∉ X}
end Adelic
namespace Adelic
variable {p : ℕ} {V : Type} [AddCommGroup V] [Module (ZMod p) V]
variable {H S : Type} [Group H] [Group S] [TopologicalSpace H] {r : H →* S}

/-- Congruence data indexed starting at the kernel of reduction modulo p. Only the restriction of each jet
to its own subgroup matters. -/
structure Layers (r : H →* S) (p : ℕ) (V : Type) [AddCommGroup V] [Module (ZMod p) V] where
  K : ℕ → Subgroup H
  first : K 0 = r.ker
  basis : ∀ x : H, ∀ o : Set H, IsOpen o → x ∈ o →
    ∃ n, ∀ y : H, x*y⁻¹ ∈ K n → y ∈ o
  jet : ℕ → H → V
  add : ∀ n, ∀ a ∈ K n, ∀ b ∈ K n, jet n (a*b) = jet n a + jet n b
  next : ∀ n, ∀ a ∈ K n, jet n a = 0 → a ∈ K (n+1)
  power : ∀ n, ∀ a ∈ K n, a^p ∈ K (n+1) ∧ jet (n+1) (a^p) = jet n a
  act : S → Module.End (ZMod p) V
  conj : ∀ g : H, ∀ a ∈ K 0, jet 0 (g*a*g⁻¹) = act (r g) (jet 0 a)
end Adelic
namespace Adelic
abbrev GQ := AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ
abbrev Above (L : ℕ) := {v : Place // L < v.p}
instance {L : ℕ} (v : Above L) : Fact v.val.p.Prime := ⟨v.val.prime⟩

/-- The integral representations and fixed reductions, indexed by both types and every prime above L. Only
values at valid parameters are used. -/
structure Tower (L : ℕ) where
  H : Above L → Type
  F : Above L → Type
  [igroup : ∀ v, Group (H v)]
  [rgroup : ∀ v, Group (F v)]
  [topology : ∀ v, TopologicalSpace (H v)]
  [hausdorff : ∀ v, T2Space (H v)]
  [finite : ∀ v, Finite (F v)]
  [simple : ∀ v, IsSimpleGroup (F v)]
  nonabelian : ∀ v, ¬ IsMulCommutative (F v)
  orders : ∀ v, Nat.card (F v) = splitOrder v.val.kind v.val.p
  reduce : ∀ v, H v →* F v
  closed : ∀ v, IsClosed ((reduce v).ker : Set (H v))
  rho : ℚ → ∀ v, GQ →* H v
  continuous : ∀ x, Valid x → ∀ v, Continuous (rho x v)
attribute [instance] Tower.igroup Tower.rgroup Tower.topology Tower.hausdorff Tower.finite Tower.simple
variable {L : ℕ}
namespace Tower
variable (T : Tower L)
def residual (x : ℚ) (v : Above L) := (T.reduce v).comp (T.rho x v)
end Tower
end Adelic
namespace Adelic
open Finset

/-- The level-one character at level h is given by this sum. -/
def stride (ℓ h : ℕ) := ∑ i ∈ range h, ℓ^i
def readDigits (ℓ h : ℕ) (d : ℕ → ℕ) := ∑ i ∈ range h, ℓ^i * d i

/-- Generation of finite tame quotients, and Frobenius conjugation modulo wild inertia. -/
structure Tame (J : Subgroup GQ) (ℓ : ℕ) where
  W : Subgroup GQ
  τ : GQ
  φ : GQ
  conj : φ*τ*φ⁻¹*(τ^ℓ)⁻¹ ∈ W
  wild : ∀ H : Subgroup GQ, IsOpen (H : Set GQ) → ∀ w ∈ W, ∃ m : ℕ, w^(ℓ^m) ∈ H
  gen : ∀ H : Subgroup GQ, IsOpen (H : Set GQ) → W ≤ H → τ ∈ H → J ≤ H
end Adelic
namespace Adelic
open scoped NumberField
open IntermediateField

/-- Normalization of absolute inertia by the orders of its projections to finite Galois quotients. -/
def InertiaOrders (I : ℕ → Subgroup GQ) : Prop :=
  ∀ (E : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ E] [IsGalois ℚ E],
    letI := NumberField.of_module_finite ℚ E
    ∀ p : ℕ, p.Prime → ∀ P : Ideal (𝓞 E), P.IsPrime → P.LiesOver (Ideal.span {(p:ℤ)}) →
      P.ramificationIdx ℤ = Nat.card ((I p).map (AlgEquiv.restrictNormalHom E))
end Adelic
namespace Adelic
open Finset
namespace Signed
variable {K : Type} [Field K] [CharZero K]
def trace (a : K →₀ ℤ) (n : ℕ) := a.sum fun x m => (m:K) * x^n
def Integral (a : K →₀ ℤ) : Prop := ∀ n, ∃ m : ℤ, trace a n = m
abbrev Qbar := AlgebraicClosure ℚ
end Signed
end Adelic
namespace Adelic.Signed
open Finset

/-- One inertia element on a flag of smooth sections. The index j is the dimension of the section, i the
cohomological degree. Use either ordinary inertia away from the coefficient or the finite inertial type. -/
structure Flag (D n : ℕ) where
  mult : ℕ → ℕ → Qbar →₀ ℕ
  alt : ℕ → Qbar →₀ ℤ
  signed : ∀ j ≤ n, ∀ x, alt j x =
    ∑ i ∈ range (2*j+1), (-1:ℤ)^i * (mult j i x : ℤ)
  betti : ∀ j ≤ n, (∑ i ∈ range (2*j+1), (mult j i).support.card) ≤ D
  ochiai : ∀ j ≤ n, Integral (alt j)
  finiteOrder : ∀ j ≤ n, ∀ i ≤ 2*j, ∀ x, mult j i x ≠ 0 → 0 < orderOf x
  weak : ∀ j < n, ∀ i < j+1, ∀ x, mult (j+1) i x ≠ 0 → mult j i x ≠ 0
  dual : ∀ j ≤ n, ∀ i ≤ 2*j, j < i → ∀ x, mult j i x ≠ 0 → mult j (2*j-i) x⁻¹ ≠ 0
end Adelic.Signed
namespace Adelic
def inertiaPower (e D : ℕ) := e * (2*D).factorial
def halfWidth := 248*58
end Adelic
namespace Adelic
variable {I Ω k k' : Type} [AddCommGroup Ω] [Field k] [Field k'] {q d M n B C ℓ : ℕ}
abbrev Eval (Ω k : Type) [AddCommGroup Ω] [Field k] := Multiplicative Ω →* kˣ
def wt (t : Eval Ω k) (a : Ω) : k := (t (Multiplicative.ofAdd a) : kˣ)
end Adelic
namespace Adelic.Sieve
open Finset Filter
variable {q : ℕ}
def Hit (R : Finset (ZMod q)) (x : ℚ) : Prop :=
  ¬ q ∣ x.den ∧ ∃ z ∈ R, (x.num : ZMod q) = z * x.den
end Adelic.Sieve
namespace Adelic
namespace Tower
variable {L : ℕ} (T : Tower L)
def sizeF (v : Above L) := Nat.card (T.F v)
end Tower
end Adelic
namespace Adelic
open Filter Finset

/-- Only a lower bound in dyadic intervals for the fixed field is needed. -/
def SplitPrimes (G : ℕ → Prop) : Prop :=
  ∃ c : ℕ, ∀ᶠ Y : ℕ in atTop, ∃ P : Finset ℕ, Y ≤ c*bits Y*P.card ∧
    ∀ q ∈ P, q.Prime ∧ G q ∧ Y ≤ q ∧ q ≤ 2*Y
namespace Tower
variable {L : ℕ} (T : Tower L)

/-- Point data on a compactified twist. Bad base points include infinity and every residue not in the chosen
open curve. -/
structure Twist (Fr : ℚ → ℕ → GQ → Prop) (B : ℕ) (v : Above L) (g : T.F v) (q : ℕ) where
  P : Type
  [pts : Fintype P]
  genus : ℕ
  ram : Fin 3 → ℕ
  defect : ∀ i, ram i ≤ T.sizeF v
  hurwitz : 2*genus + 2*T.sizeF v = 2 + ∑ i, ram i
  weil : (q : ℝ) + 1 ≤ Fintype.card P + 2*genus*Real.sqrt q
  bad : Finset (Option (ZMod q))
  boundary : none ∈ bad
  removed : bad.card ≤ B
  base : P → Option (ZMod q)
  coord : P → T.F v
  fibre : Function.Injective (fun p => (base p,coord p))
  fro : ZMod q → T.F v
  twisted : ∀ p z, base p = some z → some z ∉ bad → g * coord p = coord p * fro z
  specialize : ∀ z, some z ∉ bad → ∀ x, Valid x → Sieve.Hit {z} x →
    ∃ σ, Fr x q σ ∧ ∃ b : T.F v, b⁻¹ * fro z * b = T.residual x v σ
attribute [instance] Twist.pts
end Tower
end Adelic
namespace Adelic
open Finset
def listValues {I k : Type} [Fintype I] (f : I → k) := univ.val.map f
def extendEval {Ω k K : Type} [AddCommGroup Ω] [Field k] [Field K] (j : k →+* K)
    (t : Eval Ω k) : Eval Ω K := (Units.map j.toMonoidHom).comp t
abbrev Slots (k : Kind) := Fin k.dim
abbrev Lattice (k : Kind) := Fin k.rank → ℤ
abbrev Weights := ∀ k : Kind, Slots k → Lattice k
abbrev Residue {L : ℕ} (v : Above L) := AlgebraicClosure (ZMod v.val.p)
def Lattice.height {k : Kind} : Lattice k →+ ℤ := ∑ i, Pi.evalAddMonoidHom (fun _ => ℤ) i

/-- Spectral statements from the root decomposition. The subgroups P are intersections with proper geometric
parabolics. Only the determinant character of the radical is needed in the line condition. -/
structure RootData (w : Weights) {L : ℕ} (v : Above L) (F : Type) [Group F] where
  eig : F → Multiset (Residue v)
  conj : ∀ g a, eig (a⁻¹*g*a) = eig g
  torus : ∀ t : Eval (Lattice v.val.kind) (ZMod v.val.p), ∃ g : F,
    eig g = listValues (fun i =>
      wt (extendEval (algebraMap (ZMod v.val.p) (Residue v)) t) (w v.val.kind i))
  jordan : ∀ g : F, ∃ t : Eval (Lattice v.val.kind) (Residue v),
    eig g = listValues (fun i => wt t (w v.val.kind i))
  parabolic : Subgroup F → Prop
  line : ∀ Γ : Subgroup F, (Γ →* (Residue v)ˣ) → Prop
  radical : ∀ P, parabolic P → ∀ Γ ≤ P, ∃ f, line Γ f ∧
    ∀ g : Γ, ∃ (t : Eval (Lattice v.val.kind) (Residue v)) (s : Finset (Slots v.val.kind)),
      eig g = listValues (fun i => wt t (w v.val.kind i)) ∧
      (f g : Residue v) = wt t (∑ i ∈ s, w v.val.kind i) ∧ s.Nonempty ∧
      ∀ i ∈ s, 0 < Lattice.height (w v.val.kind i)
end Adelic
namespace Adelic
open Subgroup
open scoped commutatorElement
variable {U H k : Type} [Group U] [Group H] [Field k] {r : ℕ}

/-- The leading term of the Chevalley commutator relation with one simple argument. Nonsimple coordinates
are ordered by height. -/
structure Positive (U k : Type) [Group U] [Field k] (r : ℕ) where
  π : U →* Multiplicative (Fin r → k)
  R : Type
  N : ℕ
  ht : R → Fin N
  x : R → k → U
  kernel : π.ker ≤ closure {u | ∃ a t, 1 < (ht a).val ∧ u = x a t}
  leading : ∀ a, 1 < (ht a).val → ∃ b c : R, ∃ m : k, m ≠ 0 ∧ ∀ t : k,
    ∃ y ∈ closure {u | ∃ d v, ht a < ht d ∧ u = x d v},
      ⁅x b 1,x c t⁆ = x a (m*t) * y
structure Borel (H k : Type) [Group H] [Field k] (r : ℕ) where
  T : Subgroup H
  U : Subgroup H
  [nilpotent : Group.IsNilpotent U]
  positive : Positive U k r
  chars : T → (Fin r → kˣ)
  onto : Function.Surjective chars
  act : ∀ t : T, ∀ u : U, ∃ b : U, b.val = t.val*u.val*t.val⁻¹ ∧
    ∀ j, (positive.π b).toAdd j = chars t j * (positive.π u).toAdd j
  dimension : U → ℕ
  ambient : ℕ
  drop : ∀ u : U, ∀ j, (positive.π u).toAdd j = 0 → dimension u < ambient
attribute [instance] Borel.nilpotent
end Adelic
namespace Adelic
open Finset
variable {k I V H : Type} [Field k] [Fintype I] [AddCommGroup V] [Module k V] [Group H]
def stabilizes (ρ : H →* (V ≃ₗ[k] V)) (W : Submodule k V) : Subgroup H where
  carrier := {g | ∀ x, x ∈ W ↔ ρ g x ∈ W}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh x
    rw [map_mul,mul_apply_eq_comp]
    exact (hh x).trans (hg _)
  inv_mem' := by
    intro g hg x
    have hx := hg (ρ g⁻¹ x)
    rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one] at hx
    exact hx.symm
structure Diagonalizes {Ω : Type} [AddCommGroup Ω] (ρ : H →* (V ≃ₗ[k] V)) (w : I → Ω)
    (s : H) (t : Eval Ω k) (T : Subgroup H) where
  basis : V ≃ₗ[k] (I → k)
  m : ℕ
  inj : Function.Injective (fun z : k => z^m)
  power : ∀ x i, basis (ρ (s^m) x) i = wt t (w i)^m * basis x i
  action : ∀ g ∈ T, ∃ u : Eval Ω k, ∀ x i, basis (ρ g x) i = wt u (w i) * basis x i
end Adelic
namespace Adelic
open Subgroup Polynomial

/-- Matrix model over the prime field. A is the general linear group over its algebraic closure, G the
geometric point group. The curve at a p-element x is the one-parameter group exp(t log x). -/
structure Curves (p : ℕ) (F k A : Type) [Group F] [Field k] [Group A] [CharP k p] where
  G : Subgroup A
  i : F →* G
  inj : Function.Injective i
  exp : F → k → A
  atOne : ∀ x, x^p = 1 → exp x 1 = (i x).val
  rational : ∀ x, x^p = 1 → ∀ z : ZMod p, exp x (ZMod.castHom (dvd_refl p) k z) ∈ G
  equivariant : ∀ x, x^p = 1 → ∀ a t, exp (a*x*a⁻¹) t =
    (i a).val * exp x t * (i a).val⁻¹
  equations : Set (A → k)
  points : ∀ g, g ∈ G ↔ ∀ f ∈ equations, f g = 0
  bounded : ∀ f ∈ equations, ∀ x, x^p = 1 →
    ∃ P : k[X], P.natDegree < p ∧ ∀ t, P.eval t = f (exp x t)
namespace Curves
variable {p : ℕ} {F k A : Type} [Group F] [Field k] [Group A] [CharP k p]
  [Fact p.Prime] (C : Curves p F k A)
def generated (Γ : Subgroup F) : Subgroup A :=
  closure {y | ∃ x ∈ Γ, x^p = 1 ∧ ∃ t, y = C.exp x t}
def envelope (Γ : Subgroup F) : Subgroup C.G := (C.generated Γ).comap C.G.subtype

/-- Nori, On subgroups of GL_n(F_p), Theorem B, in the direction from rational p-elements of the envelope to
the original subgroup. -/
def Nori : Prop :=
  ∀ Γ : Subgroup F, ∀ x : F, x^p = 1 → (C.i x).val ∈ C.generated Γ →
    x ∈ closure {g | g ∈ Γ ∧ g^p = 1}
end Curves
end Adelic
namespace Adelic
open Subgroup
variable {w : Weights} {L R : ℕ} {v : Above L} {F A V : Type} [Group F] [Group A]
  [AddCommGroup V] [Module (Residue v) V]

/-- Standard point-group facts for the ambient simple algebraic group. Connected and closed refer to the
reduced algebraic subgroups over the algebraic closure. The orbit estimate uses the full centralizer as an
upper bound for the stabilizer in a Borel. -/
structure Geometry (Z : RootData w v F) (C : Curves v.val.p F (Residue v) A)
    (V : Type) [AddCommGroup V] [Module (Residue v) V] where
  adj : C.G →* (V ≃ₗ[Residue v] V)
  closed : Subgroup C.G → Prop
  connected : Subgroup C.G → Prop
  maximal : Subgroup C.G → Prop
  isBorel : Borel C.G (Residue v) v.val.kind.rank → Prop
  lie : Subgroup C.G → Submodule (Residue v) V
  dimension : Subgroup C.G → ℕ
  central : C.G → ℕ
  envelope : ∀ Γ, C.generated Γ ≤ C.G → closed (C.envelope Γ) ∧ connected (C.envelope Γ)
  dim_zero : ∀ J, closed J → connected J → dimension J = 0 → J = ⊥
  smooth : ∀ J, closed J → dimension J = Module.finrank (Residue v) (lie J)
  ambient : Module.finrank (Residue v) V = dimension ⊤
  strict : ∀ J, closed J → J ≠ ⊤ → dimension J < dimension ⊤
  normalizes : ∀ J, closed J → normalizer (J : Set C.G) ≤ stabilizes adj (lie J)
  simple : ∀ W, stabilizes adj W = ⊤ → W = ⊥ ∨ W = ⊤
  stabilizer : ∀ W, closed (stabilizes adj W)
  decompose : ∀ s : F, ∃ (T : Subgroup C.G) (t : Eval (Lattice v.val.kind) (Residue v)),
    maximal T ∧ Z.eig s = listValues (fun i => wt t (w v.val.kind i)) ∧
    Nonempty (Diagonalizes adj (w v.val.kind) (C.i s) t T)
  common : ∀ D, closed D → ∀ T, maximal T → T ≤ D →
    ∀ J, connected J → J ≤ D → ∀ x ∈ J, x^v.val.p = 1 →
    ∃ B, isBorel B ∧ B.T ≤ D ∧ x ∈ B.U
  orbit : ∀ B, isBorel B → ∀ x : B.U,
    B.ambient + v.val.kind.rank ≤ B.dimension x + central x.val
  parabolic : ∀ D, closed D → D ≠ ⊤ → ∀ B, isBorel B → B.T ⊔ B.U ≤ D →
    Z.parabolic (D.comap C.i)
end Adelic
namespace Adelic
variable {L R : ℕ} {w : Weights} {v : Above L} {F A V : Type} [Group F] [Group A]
  [AddCommGroup V] [Module (Residue v) V] {Z : RootData w v F}
  {C : Curves v.val.p F (Residue v) A}

/-- Uniform Lang-Weil bounds for centralizers, in bounded complexity. The lower bound needs only the
identity component. -/
structure Centralizers (Y : Geometry Z C V) (R : ℕ) where
  minimum : ∀ x : F, v.val.kind.rank ≤ Y.central (C.i x)
  lower : ∀ x : F, v.val.p^(Y.central (C.i x)) ≤ R * (measurement (Subgroup.zpowers x)).2
  upper : ∀ x : F, (measurement (Subgroup.zpowers x)).2 ≤ R * v.val.p^(Y.central (C.i x))
structure GroupInput (Z : RootData w v F) (R : ℕ) where
  A : Type
  [group : Group A]
  V : Type
  [add : AddCommGroup V]
  [moduleV : Module (Residue v) V]
  curves : Curves v.val.p F (Residue v) A
  nori : curves.Nori
  data : Geometry Z curves V
  estimates : Centralizers data R
end Adelic
namespace Adelic
variable {I : Type}
def reduceVec (k : Type) [Field k] (x : I → ℚ) : I → k := fun i => x i

/-- Rational adjoint coordinates at a complex base point. Density is tested on closed stabilizers.
Simplicity is in characteristic zero. -/
structure Betti (I : Type) where
  H : Type
  [group : Group H]
  adj : H →* ((I → ℚ) ≃ₗ[ℚ] (I → ℚ))
  loops : Subgroup H
  N : I → ℚ
  regular : N ≠ 0
  dense : ∀ W, loops ≤ stabilizes adj W → stabilizes adj W = ⊤
  simple : ∀ W, stabilizes adj W = ⊤ → W = ⊥ ∨ W = ⊤
attribute [instance] Betti.group
end Adelic
namespace Adelic
variable {L : ℕ} {w : Weights} {v : Above L} {F A V : Type} [Group F] [Group A]
  [AddCommGroup V] [Module (Residue v) V] {Z : RootData w v F}
  {C : Curves v.val.p F (Residue v) A} {I : Type}

/-- Reduction in a fixed rational basis of the Lie algebra. The last condition is the tangent vector of the
curve through x at t = 0. -/
structure Comparison (B : Betti I) (Y : Geometry Z C V) (Γ : Subgroup F) where
  basis : V ≃ₗ[Residue v] (I → Residue v)
  log : F → V
  one : F
  geometric : one ∈ Γ
  order : orderOf one = v.val.p
  reduction : ∀ g ∈ B.loops, ∃ b ∈ Γ,
    basis (log (b * one * b⁻¹)) = reduceVec (Residue v) (B.adj g B.N)
  tangent : ∀ J, Y.closed J → ∀ x : F, x^v.val.p = 1 →
    (∀ t, C.exp x t ∈ J.map C.G.subtype) → log x ∈ Y.lie J
end Adelic
namespace Adelic
open Polynomial
variable {p : ℕ} [Fact p.Prime] {I H F : Type} [Group H] [Group F] [TopologicalSpace H]
  {r : H →* F}
abbrev LieSpace (p : ℕ) (I : Type) := I → ZMod p

/-- Root coordinates for the adjoint representation. Simplicity here is Lie simplicity in the generating
root directions, before passing to the rational point group. -/
structure RootOperators (U : Layers r p (LieSpace p I)) where
  Root : Type
  sub : Root → ZMod p → F
  bracket : Root → Module.End (ZMod p) (LieSpace p I)
  action : ∀ a x (f : LieSpace p I →ₗ[ZMod p] ZMod p),
    ∃ P : (ZMod p)[X], P.natDegree < p ∧ P.coeff 1 = f (bracket a x) ∧
      ∀ t, P.eval t = f (U.act (sub a t) x)
  simple : ∀ W : Submodule (ZMod p) (LieSpace p I),
    (∀ a x, x ∈ W → bracket a x ∈ W) → W = ⊥ ∨ W = ⊤
variable {U : Layers r p (LieSpace p I)}

/-- Jet and nilpotence of a Chevalley root element at parameter 1. -/
structure RootLift (U : Layers r p (LieSpace p I)) where
  x : H
  power : x^p ∈ U.K 0
  nonzero : U.jet 0 (x^p) ≠ 0
  nilpotent : ∃ d : ℕ, d < p ∧ (U.act (r x) - 1)^d = 0
end Adelic
namespace Adelic
open Matrix
variable {p : ℕ} [Fact p.Prime] {I H F G : Type} [Group H] [Group F] [Group G]
  [TopologicalSpace H] {r : H →* F} {U : Layers r p (LieSpace p I)}
  [Fintype I] [DecidableEq I]

/-- The two elementary valuation facts used for the fixed lattice are clearing denominators by powers of a
uniformizer and divisibility of every entry of a matrix reducing to zero. -/
structure Model (U : Layers r p (LieSpace p I)) (ι : H →* G) where
  O : Type
  [ring : CommRing O]
  K : Type
  [field : Field K]
  j : O →+* K
  inj : Function.Injective j
  red : O →+* ZMod p
  π : O
  unif : red π = 0
  nz : j π ≠ 0
  clear : ∀ M : Matrix I I K, ∃ n : ℕ, ∃ N : Matrix I I O, j.mapMatrix N = j π ^ n • M
  divide : ∀ N : Matrix I I O, red.mapMatrix N = 0 → ∃ B : Matrix I I O, N = π • B
  adj : G →* Matrix I I K
  det : ∀ g, (adj g).det = 1
  integral : ∀ g, (∃ N : Matrix I I O, j.mapMatrix N = adj g) → g ∈ ι.range
  lift : H → Matrix I I O
  base : ∀ h, j.mapMatrix (lift h) = adj (ι h)
  reduction : ∀ h x, (red.mapMatrix (lift h)) *ᵥ x = U.act (r h) x
attribute [instance] Model.ring Model.field
end Adelic
namespace Adelic
open Subgroup
variable {PiG H G A : Type} [Group PiG] [Group H] [Group G] [Group A]
  {N : Subgroup PiG} [N.Normal] {ι : H →* G} {j : G →* A}
  {lin : PiG →* A} {geom : N →* H}

/-- Zariski closure in the faithful representation. The field group G has trivial centre and no outer
algebraic automorphisms. -/
structure ClosureData (lin : PiG →* A) (geom : N →* H) (ι : H →* G) (j : G →* A) where
  faithful : Function.Injective j
  includeH : Function.Injective ι
  restriction : ∀ n : N, lin n = j (ι (geom n))
  algebraic : Subgroup A → Prop
  closed : algebraic j.range
  conjugates : ∀ a : A, ∀ D, algebraic D → algebraic (D.comap (MulAut.conj a).toMonoidHom)
  dense : ∀ D, algebraic D → N.map lin ≤ D → j.range ≤ D
  inner : ∀ a ∈ normalizer (j.range : Set A), ∃ g : G,
    ∀ y : G, a * j y * a⁻¹ = j g * j y * (j g)⁻¹
  center : ∀ g h : G, (∀ y : G, j g * j y * (j g)⁻¹ = j h * j y * (j h)⁻¹) → g = h
end Adelic
namespace Adelic
instance (k : Kind) : Nonempty (Slots k) := by cases k <;> exact ⟨⟨0,by decide⟩⟩
variable {L R : ℕ} {w : Weights} {v : Above L} {F H : Type}
  [Group F] [IsSimpleGroup F] [Group H] [TopologicalSpace H] [CompactSpace H]
  {Z : RootData w v F} {r : H →* F} {B : Betti (Slots v.val.kind)}
  {Y : GroupInput Z R}
attribute [instance] GroupInput.group GroupInput.add GroupInput.moduleV

/-- Local data before constructing the arithmetic homomorphism. The group PiG is the arithmetic fundamental
group and N its geometric subgroup. A denotes the faithful matrix group and G the field points of the model.
-/
structure Realization (B : Betti (Slots v.val.kind)) (Y : GroupInput Z R) (r : H →* F) where
  PiG : Type
  [pg : Group PiG]
  [pt : TopologicalSpace PiG]
  N : Subgroup PiG
  [normal : N.Normal]
  A : Type
  [ag : Group A]
  [atop : TopologicalSpace A]
  [top : IsTopologicalGroup A]
  [t2 : T2Space A]
  G : Type
  [gg : Group G]
  ι : H →* G
  j : G →* A
  lin : PiG →* A
  geom : N →* H
  closed : IsClosed (geom.range : Set H)
  cont : Continuous lin
  embed : Continuous (j.comp ι)
  closure : ClosureData lin geom ι j
  comparison : Comparison B Y.data (geom.range.map r)
  layers : Layers r v.val.p (LieSpace v.val.p (Slots v.val.kind))
  operators : RootOperators layers
  root : RootLift layers
  matrix : Model layers ι
namespace Realization
attribute [instance] pg pt normal ag atop top t2 gg
variable (U : Realization B Y r)
def Represents (f : U.PiG →* H) : Prop :=
  ∀ x y, U.lin x * U.j y * (U.lin x)⁻¹ =
    U.j (U.ι (f x)) * U.j y * (U.j (U.ι (f x)))⁻¹
end Realization
end Adelic
namespace Adelic
variable {L R : ℕ} {w : Weights} {v : Above L} {F : Type} [Group F]
  {Z : RootData w v F} {Y : GroupInput Z R}
structure Horizontal (Y : GroupInput Z R) where
  u : Branch → F
  M : Type
  [ring : Ring M]
  [charM : CharP M v.val.p]
  j : F →* M
  faithful : Function.Injective j
  survives : u .zero ^ v.val.p ≠ 1
  square : (j (u .zero ^ 2) - 1) ^ v.val.p = 0
  unipotent : ∀ i, i ≠ .zero → u i ≠ 1 ∧ (j (u i) - 1) ^ v.val.p = 0
  regular : Y.data.central (Y.curves.i (u .one)) = v.val.kind.rank
  singular : v.val.kind.rank < Y.data.central (Y.curves.i (u .infty))
variable {Γ : Type} [Group Γ] {I : Subgroup Γ} {f : Γ →* F} {u : F} {n : ℕ}

/-- The strict-local root map, with its horizontal generator and pullback on a trait. The kernel condition
is the splitting over the root ring. -/
structure RootCover (I : Subgroup Γ) (f : Γ →* F) (u : F) (n : ℕ) where
  P : Type
  [pg : Group P]
  D : Type
  [dg : Group D]
  deck : P →* D
  mon : P →* F
  hor : P
  e : F ≃* F
  generator : mon hor = e u
  split : deck.ker ≤ mon.ker
  pull : I →* P
  section_eq : ∀ x : I, mon (pull x) = f x
  kummer : (deck.comp pull).range = Subgroup.zpowers (deck hor ^ n)
attribute [instance] RootCover.pg RootCover.dg
attribute [instance] Horizontal.ring Horizontal.charM
end Adelic
namespace Adelic
open Finset
variable {k A W : Type} [Field k] [Group A] [Fintype A] [AddCommGroup W] [Module k W]

/-- The first central operator and the diagonal action. -/
structure Frame (k A W : Type) [Field k] [Group A] [AddCommGroup W] [Module k W] where
  z : Module.End k W
  diag : A →* (W ≃ₗ[k] W)
  invol : ∀ x, z (z x) = x
  commute : ∀ a x, z (diag a x) = diag a (z x)
namespace Frame
variable (D : Frame k A W)
def avg : W →ₗ[k] W :=
  (Fintype.card A : k)⁻¹ • ∑ a : A, (D.diag a).toLinearMap
def P : W →ₗ[k] W := (2 : k)⁻¹ • (D.avg - D.z.comp D.avg)
variable [CharZero k]

/-- Yun (4.13) in a basis of the faithful fibre, and the scalar commutant of the irreducible frame
representation. -/
structure OddBlock (D : Frame k A W) (J V : Type) [AddCommGroup V] [Module k V] where
  act : A →* (V ≃ₗ[k] V)
  embed : (J → Module.End k V) →ₗ[k] W
  injective : Function.Injective embed
  odd : ∀ y, D.z y = -y ↔ y ∈ LinearMap.range embed
  transform : ∀ a f, D.diag a (embed f) = embed (fun i =>
    (act a).toLinearMap.comp ((f i).comp (act a).symm.toLinearMap))
  schur : ∀ u : Module.End k V, (∀ a v, act a (u v) = u (act a v)) →
    ∃ c : k, u = c • LinearMap.id
namespace OddBlock
variable {D} {V J : Type} [AddCommGroup V] [Module k V] (U : OddBlock D J V)
def scalar : (J → k) →ₗ[k] W := U.embed.comp
  ({ toFun := fun f i => f i • LinearMap.id
     map_add' := by intros; ext; simp [add_smul]
     map_smul' := by intros; ext; simp [smul_smul] } : (J → k) →ₗ[k] (J → Module.End k V))
end OddBlock
end Frame
end Adelic
namespace Adelic
open Finset Signed

/-- The eigenvalues of the normalized faithful fibre, with the frame multiplicity removed. -/
structure Fibre (q b : ℕ) where
  J : Type
  [finite : Fintype J]
  a : J → Qbar
  det : ∏ i, a i = 1
  deligne : ∀ i, ∀ e : Qbar →+* ℂ, ‖e (a i)‖ ≤ 1
namespace Fibre
attribute [instance] finite
variable {q b : ℕ} (U : Fibre q b)
def values := listValues U.a
end Fibre
end Adelic
namespace Adelic
open Signed
open scoped Classical
def pairValues (s : Multiset Qbar) := s.bind fun x => s.map (fun y => x*y)

/-- In G₂ the two orders of each off-diagonal pair account for two copies of the exterior square, which
splits as 7 plus 14. -/
def Decomposes (k : Kind) (s t : Multiset Qbar) : Prop :=
  match k with
  | .eEight => s = t
  | .gTwo => pairValues s = s.map (fun x => x*x) + 2 • (s+t)
end Adelic
namespace Adelic
open Signed
open scoped NumberField

/-- The map to the compactification. The kernel is a subquotient of lower-weight boundary cohomology. Before
twisting, the projective cohomology has integral eigenvalues. -/
structure Compactification {q b : ℕ} (U : Fibre q b) where
  V : Type
  W : Type
  inclusion : V → W
  e : Qbar →+* ℂ
  boundary : ¬Function.Injective inclusion → ∃ i, ‖e (U.a i)‖ < 1
  projective : Function.Injective inclusion → ∀ i, IsIntegral ℤ ((q:Qbar)^b * U.a i)
end Adelic
namespace Adelic
open Signed Finset

/-- Eigenvalues of a subquotient of the i-th exterior power of an endomorphism representation. The two
entries of each ratio come from the same twisted middle cohomology. -/
def Factors (D n i : ℕ) (x : Qbar) : Prop :=
  ∃ (F : Flag D n) (a b : Fin i → Qbar), x = ∏ j, a j / b j ∧
    ∀ j, F.mult n n (a j) ≠ 0 ∧ F.mult n n (b j) ≠ 0
variable {D n i ℓ e : ℕ} {k : Type} [Field k]
def Hodge (n i : ℕ) (a : ℤ) : Prop :=
  ∃ u v : Fin i → ℤ, a = ∑ j, (u j - v j) ∧
    ∀ j, 0 ≤ u j ∧ u j ≤ n ∧ 0 ≤ v j ∧ v j ≤ n

/-- Integral specialization of a characteristic root before reduction. -/
def OnLattice (D n i : ℕ) (y : kˣ) :=
  ∃ (O : Type) (_ : CommRing O) (ι : O →+* Qbar) (r : O →+* k) (x : O),
    Function.Injective ι ∧ Factors D n i (ι x) ∧ r x = (y : k)

/-- Eigenvalues on the potentially semistable module, and the finite-order diagonalization criterion in
characteristic zero. -/
structure TypeData (J : Subgroup GQ) (D n i : ℕ) where
  V : Type
  [group : Group V]
  act : J →* V
  eigen : ∀ g : J, ∃ (r : ℕ) (a : Fin r → Qbar), (∀ j, Factors D n i (a j)) ∧
    ∀ b : ℕ, (∀ j, (a j)^b = 1) → act g ^ b = 1
variable {J : Subgroup GQ} {U : Tame J ℓ} {f χ : GQ →* kˣ}
attribute [instance] TypeData.group
structure Ramification (t : TypeData J D n i) (ℓ B : ℕ) where
  W : Subgroup J
  restricted : Subgroup J
  wild : ∀ w ∈ W, ∃ m : ℕ, t.act w ^ (ℓ^m) = 1
  tame : ∀ g ∈ restricted, ∃ w ∈ W, ∃ u : J, g = w * u^B

/-- The lattice comparison is applied to a simple factor over the ramified trait. The uniformizer relation
translates its value to the original generator. -/
structure AtCoefficient (U : Tame J ℓ) (e D n i : ℕ) (f χ : GQ →* kˣ) where
  t : TypeData J D n i
  change : Ramification t ℓ (inertiaPower e D)
  weights : Set ℤ
  hodge : ∀ a ∈ weights, Hodge n i a
  semistable : Prop
  descent : change.restricted ≤ t.act.ker → semistable
  τ' : GQ
  uniformizer : ∀ ψ : GQ →* kˣ, IsOpen (ψ.ker : Set GQ) → ψ τ' = ψ U.τ ^ inertiaPower e D
  caruso : semistable → (∀ a ∈ weights, 0 ≤ a + (halfWidth:ℤ) ∧
    a + (halfWidth:ℤ) ≤ 2*(halfWidth:ℤ)) → 2*halfWidth ≤ ℓ-2 →
    inertiaPower e D*(2*halfWidth) < ℓ-1 →
    ∃ (h : ℕ) (z : kˣ) (d : ℕ → ℕ), 0 < h ∧ orderOf z = ℓ^h-1 ∧
      χ U.τ = z ^ stride ℓ h ∧ f τ' * χ τ' ^ halfWidth = z ^ readDigits ℓ h d ∧
      ∀ j < h, d j ≤ inertiaPower e D * (2*halfWidth)
end Adelic
namespace Adelic.Tower
variable {w : Weights} {L D : ℕ} {T : Tower L} {K : Type} [Group K] [Finite K]

/-- The finite quotient is Gal(K/ℚ). Only the open of the projective comparison carries the flag and lattice
data. -/
structure OnOpen (Z : ∀ v, RootData w v (T.F v)) (I : ℕ → Subgroup GQ)
    (Fr : ℚ → ℕ → GQ → Prop) (V : Set ℚ) (res : GQ →* K) (D : ℕ) where
  inside : ∀ x q σ, Fr x q σ → x ∈ V
  inertia : InertiaOrders I
  tame : ∀ v : Above L, Tame (I v.val.p) v.val.p
  χ : ∀ v : Above L, GQ →* (Residue v)ˣ
  cont : ∀ v, IsOpen ((χ v).ker : Set GQ)
  unram : ∀ v, ∀ p, p.Prime → p ≠ v.val.p → I p ≤ (χ v).ker
  frob : ∀ v, ∀ x, Valid x → ∀ q, q.Prime → q ≠ v.val.p →
    ∀ σ, Fr x q σ → (χ v σ : Residue v) = q
  realizations : ∀ x, Valid x → x ∈ V → ∀ v, ∀ f, (Z v).line (T.residual x v).range f →
    ∃ n i, n ≤ 58 ∧ i ≤ 248 ∧ (∀ p, p.Prime → p ≠ v.val.p → ∀ σ ∈ I p, res σ = 1 →
      OnLattice D n i (f ((T.residual x v).rangeRestrict σ))) ∧
      Nonempty (AtCoefficient (tame v) (Nat.card K) D n i
        (f.comp (T.residual x v).rangeRestrict) (χ v))
end Adelic.Tower
namespace Adelic
abbrev Marking := ∀ k, Betti (Slots k)

/-- The group schemes enter through their two groups of points, reduction, Lie algebra, congruence layers
and root data. Only the geometric action and the linear arithmetic action are given at the outset. -/
structure ModelAt (b : Marking) (w : Weights) (R : ℕ) {L : ℕ} (v : Above L) where
  H : Type
  F : Type
  [integral : Group H]
  [residual : Group F]
  [topology : TopologicalSpace H]
  [hausdorff : T2Space H]
  [compact : CompactSpace H]
  [finite : Finite F]
  [simple : IsSimpleGroup F]
  nonabelian : ¬ IsMulCommutative F
  order : Nat.card F = splitOrder v.val.kind v.val.p
  r : H →* F
  closed : IsClosed (r.ker : Set H)
  roots : RootData w v F
  chevalley : GroupInput roots R
  h : Horizontal chevalley
  U : Realization (b v.val.kind) chevalley r
  point : ℚ → GQ →* U.PiG
  cont : ∀ x, Valid x → Continuous (point x)
attribute [instance] ModelAt.integral ModelAt.residual ModelAt.topology ModelAt.hausdorff
  ModelAt.compact ModelAt.finite ModelAt.simple
variable {b : Marking} {w : Weights} {R L : ℕ} {v : Above L}
structure Action (M : ModelAt b w R v) where
  f : M.U.PiG →* M.H
  represents : M.U.Represents f
  cont : Continuous f
  geometric : ∀ n : M.U.N, f n = M.U.geom n
abbrev Models (b : Marking) (w : Weights) (R L : ℕ) :=
  ∀ v : Above L, ModelAt b w R v
abbrev Actions (P : Models b w R L) := ∀ v, Action (P v)
variable {P : Models b w R L}
def specialize (a : Actions P) : Tower L where
  H v := (P v).H
  F v := (P v).F
  nonabelian v := (P v).nonabelian
  orders v := (P v).order
  reduce v := (P v).r
  closed v := (P v).closed
  rho x v := (a v).f.comp ((P v).point x)
  continuous x hx v := (a v).cont.comp ((P v).cont x hx)
def rootTables (a : Actions P) : ∀ v, RootData w v ((specialize a).F v) :=
  fun v => (P v).roots
def baseChange (a : Actions P) (v : Above L) : (P v).U.N →* (P v).F :=
  ((P v).r.comp (a v).f).comp (P v).U.N.subtype
end Adelic
namespace Adelic
variable {b : Marking} {w : Weights} {R L S B : ℕ} {v : Above L}
  {P : Models b w R L} {a : Actions P} {I : ℕ → Subgroup GQ}
  {G : ℕ → Prop} {Fr : ℚ → ℕ → GQ → Prop}
def vertical (a : Actions P) (v : Above L) (J : Subgroup (P v).U.PiG) :=
  J ≤ ((P v).r.comp (a v).f).ker
def TameOrders (M : ModelAt b w R v) (p : ℕ) :=
  ∀ i, p.Coprime (orderOf (M.h.u i))

/-- On U over K all horizontal points are unramified. At a place away from S and the coefficient the
remaining test is the generic vertical inertia. The quotient by that inertia is the one given by purity. -/
structure Trait (a : Actions P) (I : ℕ → Subgroup GQ) (v : Above L) (p : ℕ) where
  J : Subgroup (P v).U.PiG
  comparison : ∀ x ∈ J, ∀ y, Commute ((P v).U.lin x) ((P v).U.j y)
  unramified : ∀ x, Valid x → (∀ i, ¬p ∣ size x i) →
    ∀ σ ∈ I p, (P v).point x σ ∈ Subgroup.normalClosure (J : Set (P v).U.PiG)
  abhyankar : vertical a v J → TameOrders (P v) p → ∀ x, Valid x →
    ∀ i, p ∣ size x i → Nonempty (RootCover (I p) ((specialize a).residual x v)
      ((P v).h.u i) ((size x i).factorization p))
structure ModelsOverU (a : Actions P) (I : ℕ → Subgroup GQ) (G : ℕ → Prop)
    (Fr : ℚ → ℕ → GQ → Prop) (S B : ℕ) where
  two : 2 ∣ S
  avoids : ∀ q, G q → ¬q ∣ S
  trait : ∀ v : Above L, ∀ p, p.Prime → p ≠ v.val.p → ¬p ∣ S → Trait a I v p
  /-- The smooth proper compactification at a split prime. At the three disjoint sections use the tame root
  parameters. H⁰ base change preserves transitivity. Point coordinates refer to the twist by g. -/
  twists : ∀ (v : Above L) (q : ℕ) (hp : q.Prime) (hg : G q) (he : q ≠ v.val.p),
    vertical a v (trait v q hp he (avoids q hg)).J → TameOrders (P v) q →
    (∀ y z, ∃ n, baseChange a v n * y = z) →
    ∀ g, Nonempty ((specialize a).Twist Fr B v g q)
end Adelic
namespace Adelic
open Finset Signed
open scoped Classical

/-- Normalized odd compact supports. In the triangle of Yun (4.15) the adjacent terms are IC in degree j and
the correction in degree j-1, where j is measured from the middle. -/
structure Graded {q b : ℕ} (U : Fibre q b) (m : ℕ) (c : ℕ → ℚ) where
  mult : ℕ → Qbar →₀ ℕ
  signed : Qbar →₀ ℤ
  ic : ℤ → Prop
  correction : ℤ → Prop
  degree : ∀ j, ic j → j = 0
  support : ∀ j, correction j → j ≤ -2
  triangle : ∀ i x, mult i x ≠ 0 → ic ((i:ℤ)-2*b) ∨ correction ((i:ℤ)-2*b-1)
  middle : ∀ x, mult (2*b) x = m * U.values.count x
  deligne : ∀ i < 2*b, ∀ x, mult i x ≠ 0 → ∀ e : Qbar →+* ℂ, ‖e x‖ < 1
  alternation : ∀ x, signed x = ∑ i ∈ range (4*b+1), (-1:ℤ)^i * (mult i x : ℤ)
  traceFormula : ∀ n, trace signed (n+1) = (c n : Qbar)

/-- Geometric Frobenius on the middle degree. The elements on the arithmetic side have the inverse spectrum.
-/
structure ClosedPoint (k : Kind) (q : ℕ) (c : ℕ → ℚ) where
  faithful : Fibre q k.half
  project : Compactification faithful
  odd : Graded faithful (2^k.rank) c
  adj : Slots k → Qbar
  decomposition : Decomposes k faithful.values (listValues adj)
  dual : (listValues adj).map Inv.inv = listValues adj

/-- The odd block after coefficient extension, with the action on the whole cohomology before projecting. -/
structure Packet (k : Kind) where
  A : Type
  [group : Group A]
  [finite : Fintype A]
  K : Type
  [field : Field K]
  [char : CharZero K]
  W : Type
  [add : AddCommGroup W]
  [moduleW : Module K W]
  V : Type
  [addV : AddCommGroup V]
  [moduleV : Module K V]
  [nonzero : Nontrivial V]
  D : Frame K A W
  block : D.OddBlock (Fin k.degree) V
namespace Packet
attribute [instance] group finite field char add moduleW addV moduleV nonzero
variable {k : Kind} (U : Packet k)
def Projects : Prop :=
  (∀ x, U.D.P (U.D.P x) = U.D.P x) ∧
  Function.Injective U.block.scalar ∧ LinearMap.range U.D.P = LinearMap.range U.block.scalar ∧
  ∀ (g : Module.End U.K U.W) (e : Equiv.Perm U.A),
    (∀ a x, g (U.D.diag a x) = U.D.diag (e a) (g x)) →
    (∀ x, g (U.D.z x) = U.D.z (g x)) → ∀ x, g (U.D.P x) = U.D.P (g x)
end Packet
variable {b : Marking} {w : Weights} {R L D : ℕ} {P : Models b w R L} {a : Actions P}
  {I : ℕ → Subgroup GQ} {G : ℕ → Prop} {Fr : ℚ → ℕ → GQ → Prop}
  {V : Set ℚ} {K : Type} [Group K] [Finite K] {res : GQ →* K}
open Signed
open scoped NumberField
def ClosedPoint.reduction {k : Kind} {q : ℕ} {c : ℕ → ℚ} (Q : ClosedPoint k q c)
    {E : Type} [Field E] (s : Multiset E) : Prop :=
  ∃ (r : 𝓞 Qbar →+* E) (z : Slots k → E), s = listValues z ∧
    ∀ i (y : 𝓞 Qbar), (y:Qbar) = (q:Qbar)^58 * (Q.adj i)⁻¹ → z i = r y / (q:E)^58

/-- Specialization of the lisse sheaves, traces of the frame family minus its quotient, and reduction of the
characteristic polynomial. -/
def AtSplit (a : Actions P) (G : ℕ → Prop) (Fr : ℚ → ℕ → GQ → Prop) :=
  ∀ x, Valid x → ∀ q, q.Prime → G q → ∀ σ, Fr x q σ → ∀ k,
    ∃ c : ℕ → ℚ, ∀ v : Above L, v.val.kind = k → q ≠ v.val.p →
      ∃ Q : ClosedPoint k q c, Q.reduction
        ((rootTables a v).eig ((specialize a).residual x v σ))

/-- The cohomological comparison in large characteristic. The carrier test uses one closed fibre per
coefficient. No condition of good reduction at the coefficient is imposed on the rational parameter. -/
structure ComparisonData (a : Actions P) (I : ℕ → Subgroup GQ) (G : ℕ → Prop)
    (Fr : ℚ → ℕ → GQ → Prop) (V : Set ℚ) (res : GQ →* K) (D : ℕ) where
  special : AtSplit a G Fr
  q : Above L → ℕ
  fibre : ∀ v, Fibre (q v) v.val.kind.half
  compactification : ∀ v, Compactification (fibre v)
  flags : (∀ v, Function.Injective (compactification v).inclusion) →
    Tower.OnOpen (rootTables a) I Fr V res D

/-- External inputs at the two types. The bounds, bad primes, comparison field, open, inertia and Frobenius
conventions are fixed before the choice of threshold. A model is specified on every sufficiently far tail.
-/
structure Families where
  b : Marking
  w : Weights
  R : ℕ
  D : ℕ
  B : ℕ
  S : ℕ
  positive : 0 < S
  K : Type
  [group : Group K]
  [finite : Finite K]
  res : GQ →* K
  I : ℕ → Subgroup GQ
  G : ℕ → Prop
  primes : SplitPrimes G
  V : Set ℚ
  Fr : ℚ → ℕ → GQ → Prop
  frames : ∀ k : Kind, Packet k
  start : ℕ
  models : ∀ L, start ≤ L → Models b w R L
  geometry : ∀ L (h : start ≤ L) (a : Actions (models L h)),
    (∀ k, (frames k).Projects) → ModelsOverU a I G Fr S B
  comparison : ∀ L (h : start ≤ L) (a : Actions (models L h)),
    (∀ k, (frames k).Projects) → ComparisonData a I G Fr V res D
attribute [instance] Families.group Families.finite

/-- The two product assertions with identical integer set and cutoff. Both maps specialize the unique
arithmetic extension on each factor. -/
theorem exceptional_families (Y : Families) :
    ∃ (L : ℕ) (h : Y.start ≤ L) (a : Actions (Y.models L h)),
      (∀ a' : Actions (Y.models L h), ∀ v, (a' v).f = (a v).f) ∧
      ∃ (X : Set ℕ) (Z : Set ℚ), (∀ n ∈ X, 1 < n) ∧ (∀ x ∈ Z, x ≠ 0 ∧ x ≠ 1) ∧
        (∀ z : ℤ, (z : ℚ) ∈ Z ↔ ∃ n ∈ X, z = (n : ℤ)) ∧
        Estimate 1 (natMiss X) ∧ Estimate 2 (ratMiss Z) ∧
        Function.Surjective (fun σ : GQ => fun n : X => fun v : Above L =>
          (a v).f ((Y.models L h v).point (n.val : ℚ) σ)) ∧
        Function.Surjective (fun σ : GQ => fun x : Z => fun v : Above L =>
          (a v).f ((Y.models L h v).point x.val σ)) := by
  sorry
end Adelic
