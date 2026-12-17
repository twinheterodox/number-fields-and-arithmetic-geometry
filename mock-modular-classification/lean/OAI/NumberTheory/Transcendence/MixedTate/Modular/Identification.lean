-- Adapted from openai/math (Apache-2.0) for Lean 4.36.0. See PROVENANCE.md.
module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Slash
public import OAI.NumberTheory.Transcendence.MixedTate.Rankin.Petersson

/-!
# Identification of the newform definition

`Identification` corroborates the trace-kernel and q-expansion tests in
our definition of newform with classical definitions. We use the Γ₁
convention (orthogonality to oldforms including all characters).
We test Petersson orthogonality by actual integrals (hyperbolic volume),
allowing as usual integration at a finite-index auxiliary level, so that
one can use an honest fundamental domain instead of needing orbifolds
at small levels. We quantify over auxiliary subgroup and fundamental domain
(using the `SiegelDomain` notion in our work on Rankin integrals).

Applies also to the definition in `Newform` via `Weight.two`.
In weight two we also give an identification of our `Orbit` formalism with
embeddings of a coefficient field (`EmbedSpec`).
-/

@[expose] public section
noncomputable section

open CongruenceSubgroup ModularForm UpperHalfPlane MeasureTheory
open scoped MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular
namespace Weight

variable {N : ℕ}

/-- Hecke operator at t > 0, using the classical upper triangular formula,
on a form of character ε. -/
def op (m : ℕ) (ε : DirichletCharacter ℂ N) (t : ℕ) (f : ℍ → ℂ) : ℍ → ℂ :=
  ∑ a ∈ t.divisors, ε a • ∑ b ∈ Finset.range (t/a),
    f ∣[wt m] Bmat a b ((t/a : ℕ) : ℚ)

/-- Slash by diag(d,1), the degeneration map (thus f(dz) times the nonzero
d^(weight − 1); see `slash_V` and `smul_V`). -/
def degenerate (m d : ℕ) (f : ℍ → ℂ) : ℍ → ℂ := f ∣[wt m] Vmat d

/-- Classical Petersson newness at Γ₁ level N: orthogonality against
lower forms under all degeneration maps. -/
def PeterssonNew (m N : ℕ) {Γ : Subgroup SL(2, ℤ)}
    (F : Rankin.SiegelDomain Γ) (f : ℍ → ℂ) : Prop :=
  ∀ (M d : ℕ), M < N → M*d ∣ N → ∀ g : Forms m M,
    (∫ z in F.carrier, petersson (wt m) f (degenerate m d g) z) = 0

structure Identification : Prop where
  degenerate_level {m N M d : ℕ} [NeZero N] (hd : M*d ∣ N) (f : Forms m M) :
    ∃ g : Forms m N, ⇑g = degenerate m d f
  domain (N : ℕ) [NeZero N] :
    ∃ Γ : Subgroup SL(2, ℤ), Γ.FiniteIndex ∧ Γ ≤ Gamma1 N ∧ Nonempty (Rankin.SiegelDomain Γ)
  integrable {m N : ℕ} [NeZero N] {Γ : Subgroup SL(2, ℤ)}
      (F : Rankin.SiegelDomain Γ) (f g : Forms m N) :
    IntegrableOn (petersson (wt m) f g) F.carrier
  new_iff {m N : ℕ} [NeZero N] {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
      (h : Γ ≤ Gamma1 N) (F : Rankin.SiegelDomain Γ) (f : Forms m N) :
    IsNew m N f ↔ PeterssonNew m N F f
  op_level {m N : ℕ} [NeZero N] {ε : DirichletCharacter ℂ N} (f : Forms m N)
      (h : HasCharacter m f ε) {t : ℕ} (ht : 0 < t) :
    ∃ g : Forms m N, ⇑g = op m ε t f ∧ HasCharacter m g ε
  eigen_iff {m N : ℕ} [NeZero N] {ε : DirichletCharacter ℂ N} (f : Forms m N)
      (h : HasCharacter m f ε) (h₁ : coeff f 1 = 1) :
    Hecke m ε (coeff f) ↔ ∀ t, 0 < t → ∃ c : ℂ, op m ε t f = c • (f : ℍ → ℂ)
  /-- Also covers the convention testing only good primes (on new forms). -/
  eigen_good {m N : ℕ} [NeZero N] {ε : DirichletCharacter ℂ N} (f : Forms m N)
      (h : HasCharacter m f ε) (h₁ : coeff f 1 = 1) (h' : IsNew m N f) :
    (∀ᶠ p : ℕ in Filter.atTop, p.Prime → ∃ c : ℂ, op m ε p f = c • (f : ℍ → ℂ)) →
    Hecke m ε (coeff f)

end Weight

end OAI.NumberTheory.Transcendence.MixedTate.Modular
