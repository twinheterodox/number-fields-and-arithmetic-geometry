module

public import Mathlib

/-!
# Separation and positivity for Ono's Kloosterman–Bessel sums

The two signs use the same half-argument x. Modified means the index is
negative in the Kloosterman sum and the Bessel power series is unsigned.
The real part of the character sum equals the full sum by pairing u and -u.

The separation results use finite period orbits and single-valued
coefficient realizations. The statements on nonzero sums also use the
classical Fourier expansion. Positivity is independent of period theory.
Only its weight-two case uses the Weil estimate.
-/

@[expose] public section
noncomputable section
namespace OnoSums
open IntermediateField NormedSpace Real Finset

abbrev A := algebraicClosure ℚ ℂ

abbrev Paired := Subalgebra A (ℂ × ℂ)

/-- Each element is a simultaneous pair of evaluations. Vanishing at the first point implies vanishing at the second. -/
def Preserves (R : Paired) : Prop := ∀ z ∈ R, z.1 = 0 → z.2 = 0

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- P goes from de Rham to Betti coordinates, Q is its inverse and C is the rational involution. -/
structure Systems (ι : Type) where
  d : ι → ℕ
  P : (i : ι) → Mat (d i)
  Q : (i : ι) → Mat (d i)
  C : (i : ι) → Mat (d i)
  pq : ∀ i, P i * Q i = 1
  qp : ∀ i, Q i * P i = 1
  invol : ∀ i, C i * C i = 1
  rational : ∀ i j k, ∃ q : ℚ, C i j k = q

variable {ι : Type}

def single (B : Systems ι) (i : ι) := B.Q i * B.C i * B.P i

def svField (B : Systems ι) (i : ι) : IntermediateField A ℂ :=
  IntermediateField.adjoin A {z | ∃ j k, single B i j k = z}

def paired {n : ℕ} (R : Paired) (M N : Mat n) : Prop :=
  ∀ i j, (M i j,N i j) ∈ R

/-- The Lie algebra has a surjective Tate differential and is stable under the involution. The orbit condition concerns a finite set of systems, their duals and the Tate period normalized by 2i. -/
def finiteOrbit (B : Systems ι) (s : Finset ι) : Prop :=
  ∃ L : Submodule ℂ (((i : ι) → Mat (B.d i)) × ℂ),
    (∃ X, (X, (1 : ℂ)) ∈ L) ∧
    (∀ X a, (X,a) ∈ L → ((fun i => B.C i * X i * B.C i), a) ∈ L) ∧
    ∀ X a, (X,a) ∈ L → ∃ R : Paired, Preserves R ∧
      ((Real.pi : ℂ),Complex.exp a * (Real.pi : ℂ)) ∈ R ∧
      ∀ i ∈ s, paired R (B.P i) (exp (X i) * B.P i) ∧
        paired R (B.Q i) (B.Q i * exp (-X i))

def orbit (B : Systems ι) := ∀ s : Finset ι, finiteOrbit B s

inductive Sign
  | modified
  | ordinary

structure WeightLevel where
  k : ℕ
  N : ℕ
  positive : 0 < N
  weight : 2 ≤ k
  parity : Even k

def phase (s : Sign) (m n : ℕ) {c : ℕ} (u : (ZMod c)ˣ) : ZMod c :=
  (match s with | .modified => -(m : ZMod c) | .ordinary => (m : ZMod c)) * u.val +
    (n : ZMod c) * (u⁻¹).val

def kloosterman (s : Sign) (m n c : ℕ) : ℝ :=
  if h : 0 < c then
    let _ : NeZero c := ⟨h.ne'⟩
    ∑ u : (ZMod c)ˣ, (ZMod.stdAddChar (phase s m n u)).re
  else 0

/-- The variable x is half of the Bessel argument. -/
def power (ν : ℕ) (x : ℝ) (l : ℕ) : ℝ :=
  x^(ν + 2*l) / ((l.factorial : ℝ) * (l+ν).factorial)

def bessel (s : Sign) (ν : ℕ) (x : ℝ) : ℝ :=
  ∑' l : ℕ, (match s with | .modified => 1 | .ordinary => (-1 : ℝ)^l) * power ν x l

def halfArg (m n : ℕ) : ℝ := 2 * π * √((m:ℝ)*n)

def summand (s : Sign) (p : WeightLevel) (m n j : ℕ) : ℝ :=
  let c := p.N * j
  kloosterman s m n c / c * bessel s (p.k-1) (halfArg m n / c)

def series (s : Sign) (p : WeightLevel) (m n : ℕ) := ∑' j, summand s p m n (j+1)

def Weil : Prop := ∀ m n c : ℕ, 0 < m → 0 < n → 0 < c →
  |kloosterman .modified m n c| ≤ (c.divisors.card : ℝ) * √((c:ℝ) * Nat.gcd (Nat.gcd m n) c)

def factor (p : WeightLevel) (m n : ℕ) : ℝ :=
  2 * (-1 : ℝ)^(p.k/2) * (√((n:ℝ)/m))^(p.k-1)

def diagonal (s : Sign) (m n : ℕ) : ℂ :=
  match s with
  | .modified => 0
  | .ordinary => if m = n then 1 else 0

abbrev Fourier := WeightLevel → Sign → ℕ → ℕ → ℂ

def expansion (a : Fourier) : Prop :=
  ∀ p s m n, 0 < m → 0 < n →
    a p s m n = diagonal s m n + (π:ℂ) * factor p m n * series s p m n

def field (a : Fourier) (p : WeightLevel) : IntermediateField A ℂ :=
  IntermediateField.adjoin A {z | ∃ s m n, 0 < m ∧ 0 < n ∧ a p s m n = z}

def joint (a : Fourier) : IntermediateField A ℂ := ⨆ p, field a p

def realization (a : Fourier) (B : Systems WeightLevel) :=
  ∀ i, field a i ≤ svField B i

/-- Lemma 3. Separation for an arbitrary family with the finite orbit property. -/
theorem central {ι : Type} (B : Systems ι) (ho : orbit B) :
    Transcendental (⨆ i, svField B i : IntermediateField A ℂ) (Real.pi : ℂ) := by
  sorry

/-- Theorem 2. Separation from the joint coefficient field at all weights and levels. -/
theorem separation_pi (a : Fourier) (B : Systems WeightLevel)
    (hr : realization a B) (ho : orbit B) : Transcendental (joint a) (π:ℂ) := by
  sorry

/-- Theorem 2. Both signs, with transcendence over the joint field. -/
theorem nonzero_sums (a : Fourier) (B : Systems WeightLevel) (hr : realization a B)
    (ho : orbit B) (hf : expansion a) (s : Sign) (p : WeightLevel)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hs : series s p m n ≠ 0) :
    Transcendental (joint a) (series s p m n : ℂ) := by
  sorry

variable {m n : ℕ}

/-- Theorem 1. A nonzero modified sum is transcendental. -/
theorem ono (a : Fourier) (B : Systems WeightLevel) (hr : realization a B)
    (ho : orbit B) (hf : expansion a) (p : WeightLevel)
    (hm : 0 < m) (hn : 0 < n) (hs : series .modified p m n ≠ 0) :
    Transcendental ℚ (series .modified p m n : ℂ) := by
  sorry

/-- Theorem 1. Positivity at divisible indices, using Weil only in weight two. -/
theorem positive (p : WeightLevel) (hw : p.k = 2 → Weil)
    (hm : 0 < m) (hn : 0 < n) (hd : p.N ∣ m) (he : p.N ∣ n) :
    0 < series .modified p m n := by
  sorry

/-- Theorem 1. All positive indices at level one. -/
theorem level_one (a : Fourier) (B : Systems WeightLevel) (hr : realization a B)
    (ho : orbit B) (hf : expansion a) (p : WeightLevel) (hw : p.k = 2 → Weil)
    (hl : p.N = 1) (hm : 0 < m) (hn : 0 < n) :
    Transcendental ℚ (series .modified p m n : ℂ) := by
  sorry

end OnoSums

/-!
# Fourier fields, the vanishing criterion and Fonseca's prediction

The inputs below are conditional. They record the oldform and cohomology
coordinates, two cusp expansions, the classical twist and lattice data,
the individual Galois images and period orbit. The projection test uses
only finite algebraic data after these inputs have been supplied.
-/
namespace OnoSums
open IntermediateField Filter Topology Real

section
variable {I : Type} [Fintype I]

def row (u : I → A) (v : I → ℂ) : ℂ := ∑ i, (u i : ℂ) * v i

def Separates (u : ℕ+ → I → A) :=
  ∀ f : (I → A) →ₗ[A] A, (∀ n, f (u n) = 0) → f = 0

end

structure PlaneData (I : Type) where
  u : ℕ+ → I → A
  t : I → ℂ
  slope : I → ℂ
  M : I → I → A
  Q : ℕ+ → I → A
  H : ℕ+ → ℕ+ → A
  mu : ℕ+ → I → A
  nu : ℕ+ → I → A
  pos : ℕ+ → I → ℂ
  corr : ℕ+ → I → ℂ

namespace PlaneData
variable {I : Type} [Fintype I] (d : PlaneData I)

def pair (x : I → ℂ) (i : I) : ℂ := row (d.M i) x

end PlaneData

def imageU (t b : ℂ) : ℂ × ℂ := (b / t, 1 / t)

namespace PlaneData
variable {I : Type} [Fintype I]

structure BasisData (d : PlaneData I) (a : Fourier) (p : WeightLevel) where
  scale : ∀ i, d.t i ≠ 0
  good : ℕ → Prop
  eigen : ℕ → I → A
  adjoint : ∀ l, good l → ∀ i j, eigen l i * d.M i j = eigen l j * d.M i j
  copies : ∀ i j, (∀ l, good l → eigen l i = eigen l j) →
    d.t i = d.t j ∧ d.slope i = d.slope j
  primitive : ∀ i, ∃ j, (∀ l, good l → eigen l i = eigen l j) ∧ d.u 1 j = 1
  normalization : ∀ i, d.Q 1 i = ((p.k-2).factorial : A) * d.u 1 i
  perfect : Function.Injective d.pair
  expansion : Separates d.u
  positive : ∀ (m n : ℕ+), a p .ordinary m n = row (d.u n) (d.pos m)
  weak : ∀ (m n : ℕ+), a p .modified m n = (d.H m n : ℂ) + row (d.u n) (d.corr m)
  petersson : ∀ m i, (d.Q m i : ℂ) = -d.pair (fun j => d.pos m j / d.t j) i
  betti : ∀ m i, ((d.mu m i : ℂ) + d.corr m i,(d.nu m i : ℂ)) =
    (-d.pos m i) • imageU (d.t i) (d.slope i)

end PlaneData

namespace PlaneData
variable {I : Type}

structure AtZero (d : PlaneData I) where
  q : ℕ → ℂ
  limit : Tendsto q atTop (𝓝 1)
  U : ℕ → I → ℂ
  expansion : ∀ l i, HasSum (fun n : ℕ+ => (d.u n i : ℂ) * q l ^ (n:ℕ)) (U l i)
  vanishing : ∀ i, Tendsto (fun l => U l i) atTop (𝓝 0)

structure AtPole (d : PlaneData I) (m : ℕ+) where
  q : ℕ → ℂ
  r : ℕ → ℂ
  v : ℕ → ℂ
  z : ℂ
  nz : z ≠ 0
  punctured : ∀ l, q l ≠ 0
  infinity : Tendsto q atTop (𝓝 0)
  limit : Tendsto r atTop (𝓝 z)
  weight : Tendsto v atTop (𝓝 0)
  U : ℕ → I → ℂ
  H : ℕ → ℂ
  tail : ℕ → ℂ
  vanish : ∀ i, Tendsto (fun l => U l i) atTop (𝓝 0)
  regular : Tendsto tail atTop (𝓝 0)
  cusp : ∀ l i, HasSum (fun n : ℕ+ => (d.u n i : ℂ) * r l ^ (n:ℕ) * v l) (U l i)
  expansion : ∀ l, HasSum (fun n : ℕ+ => (d.H m n : ℂ) * r l ^ (n:ℕ)) (H l)
  modular : ∀ l, ((r l ^ (m:ℕ))⁻¹ + H l) * v l = (q l ^ (m:ℕ))⁻¹ + tail l

end PlaneData

abbrev tau : ℂ := (π:ℂ)

abbrev piField := IntermediateField.adjoin A {tau}

section
variable {J : Type}

def rowsField (L : J → WeightLevel) (f : Fourier) (s : Sign) (first : Bool) :=
  IntermediateField.adjoin A {z | ∃ (j : J) (m n : ℕ+), (first = true → m = 1) ∧
    f (L j) s m n = z}

def sums : Fourier := fun p s m n => series s p m n

def withPi (E : IntermediateField A ℂ) :=
  E ⊔ IntermediateField.adjoin A {tau}

end

def gen {I : Type} (x : I → ℂ) := IntermediateField.adjoin A (Set.range x)

def pureDegree (E : IntermediateField A ℂ) (d : ℕ) : Prop :=
  Algebra.trdeg A E = (d : Cardinal) ∧
    ∃ x : Fin d → ℂ, AlgebraicIndependent A x ∧ gen x = E

structure FieldTable (P M J I : IntermediateField A ℂ) (u h : ℕ) : Prop where
  positive : pureDegree P (u + h)
  negative : pureDegree M u
  both : pureDegree (P ⊔ M) (2*u + h)
  ordinary : pureDegree J (u + h + 1)
  modified : pureDegree I (u + 1)
  combined : pureDegree (J ⊔ I) (2*u + h + 1)
  coefficients : P ⊓ M = ⊥
  ordinaryEq : J = withPi P
  modifiedEq : I = withPi M
  common : J ⊓ I = piField

structure Frame where
  p : ℂ
  q : ℂ
  hp : p ≠ 0
  hq : q ≠ 0
  t : ℂ
  ht : t ≠ 0
  b : ℂ

namespace Frame
variable (F : Frame)

def period : Mat 2 := !![F.p, F.p * (F.t - F.b); F.q, F.q * (-F.t - F.b)]

def acted (g : Mat 2) : Mat 2 :=
  !![F.p, F.p; F.q, -F.q] * g * !![1, -F.b; 0, F.t]

end Frame

section
open ComplexConjugate

def kernel (l : ℕ) (z s : ℂ) : ℂ := conj z ^ l / (Complex.normSq z : ℂ) ^ s

end

structure IdealExpansion where
  I : Type
  fin : Fintype I
  Y : Type
  cls : Y → I
  x : Y → ℤ
  y : Y → ℤ
  z : Y → ℂ
  a : I → ℤ
  b : I → ℤ
  c : I → ℤ
  M : ℕ
  modulus : NeZero M
  w : I → ℂ → ℂ
  eps : I → ZMod M → ZMod M → A
  phase : ZMod M → A

namespace IdealExpansion
variable (d : IdealExpansion)

abbrev Index := d.I × ZMod d.M × ZMod d.M

abbrev indices : Fintype d.Index :=
  let _ := d.fin
  let _ := d.modulus
  inferInstanceAs (Fintype (d.I × ZMod d.M × ZMod d.M))

def residue (v : d.Y) : d.Index := (d.cls v,d.x v,d.y v)

def normForm (v : d.Y) : ℤ :=
  d.a (d.cls v) * d.x v ^ 2 + d.b (d.cls v) * d.x v * d.y v + d.c (d.cls v) * d.y v ^ 2

def raw (v : d.Y) (s : ℂ) :=
  d.w (d.cls v) s * (d.eps (d.cls v) (d.x v) (d.y v) : ℂ) * (d.phase (d.normForm v) : ℂ)

def weight (i : d.Index) (s : ℂ) :=
  d.w i.1 s * (d.eps i.1 i.2.1 i.2.2 : ℂ) *
    (d.phase ((d.a i.1 : ZMod d.M) * i.2.1 ^ 2 + (d.b i.1 : ZMod d.M) * i.2.1 * i.2.2 +
      (d.c i.1 : ZMod d.M) * i.2.2 ^ 2) : ℂ)

end IdealExpansion

structure LatticeData (l : ℕ) (Ω value : ℂ) where
  ideal : IdealExpansion
  K : ideal.Index → ℂ → ℂ
  L : ℂ → ℂ
  region : Set ℂ
  center : ℂ
  connected : IsPreconnected region
  inside : center ∈ region
  critical : (l : ℂ) ∈ region
  additive : ∀ᶠ s in 𝓝 center,
    HasSum (fun v => ideal.raw v s * kernel l (ideal.z v) s) (L s)
  lattice : ∀ᶠ s in 𝓝 center, ∀ i : ideal.Index,
    HasSum (fun j : {v // ideal.residue v = i} => kernel l (Ω*ideal.z j.val) s) (K i s)
  contL : AnalyticOnNhd ℂ (fun s => kernel l Ω s * L s) region
  contK : let _ := ideal.indices
          AnalyticOnNhd ℂ (fun s => ∑ i, ideal.weight i s * K i s) region
  special : L l = value
  algebraic : ∀ i, ideal.w i l ∈ A
  torsion : ∀ i, K i l ∈ A

section
open Polynomial

structure Paths (r : ℕ) (Ω : ℂ) where
  Γ : Type
  R : Γ → ℂ[X]
  deg : ∀ δ, (R δ).degree < ↑(r+1 : ℕ)
  x : Γ → A
  finite : Γ → Prop
  L : Γ → ℂ
  lattices : ∀ γ, finite γ → Nonempty (LatticeData (r+1) Ω (L γ))
  mellin : ∀ γ, finite γ → (R γ).eval (x γ : ℂ) = ((- (r.factorial : A) : A) : ℂ) * L γ
  level : ℕ
  pos : 0 < level
  lower : ∀ j : ℕ, 0 < j → ∃ η, finite η ∧ x η = ((level : A) * (j : A))⁻¹
  cocycle : ∀ δ η, finite η → x η ≠ x δ → ∃ (γ : Γ) (c : A), finite γ ∧
    (R η).eval (x η : ℂ) = (c : ℂ)^r * (R γ).eval (x γ : ℂ) + (R δ).eval (x η : ℂ)

namespace Paths
variable {r : ℕ} {Ω : ℂ} (P : Paths r Ω)

def coordinate (x : ℂ) : Prop :=
  ∃ (m : ℕ) (u : Fin m → A) (δ : Fin m → P.Γ) (n : Fin m → ℕ),
    x = row u (fun i => (P.R (δ i)).coeff (n i))

end Paths
end

def Tate : ℂ := ((2 : ℕ) : ℂ)*tau*Complex.I

namespace Frame

structure CMData (F : Frame) (Ω : ℂ) (l : ℕ) : Prop where
  nonzero : Ω ≠ 0
  pairing : ∃ a b : A, a ≠ 0 ∧ (a:ℂ) * F.period.det = (b:ℂ) * Tate^l
  cocycle : ∃ (r : ℕ) (P : Paths r Ω), l = r+1 ∧ P.coordinate F.p ∧ P.coordinate F.q

end Frame

section
open ZMod
variable {s : ℕ} [NeZero s]

def twistWeights (χ : ZMod s → ℂ) : ZMod s → ℂ :=
  dft.symm fun a => χ (-a)

def invariant (w : ZMod s → ℂ) : Prop :=
  ∀ (u : (ZMod s)ˣ) j, w ((u^2).val * j) = w j

def fourierTwist (w : ZMod s → ℂ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  (∑ j, w j * stdAddChar (j*(n:ZMod s))) * f n

def eigensystem (good : ℕ → Prop) (c eigenval f : ℕ → ℂ) : Prop :=
  ∀ p, good p → ∀ n : ℕ, 0 < n → f (p*n) + (if p ∣ n then c p * f (n/p) else 0) = eigenval p * f n

structure TwistSystem (s : ℕ) [NeZero s] (e : A) where
  χ : ZMod s → ℂ
  alg : ∀ a, χ a ∈ A
  evenOdd : ∀ a, χ (-a) = (e:ℂ) * χ a
  mult : ∀ m n : ZMod s, χ (m*n) = χ m * χ n
  unital : χ 1 = 1
  quadratic : invariant χ
  good : ℕ → Prop
  away : ∀ p, good p → χ p ^ 2 = 1
  c : ℕ → ℂ
  eigenval : ℕ → ℂ
  f : ℕ → ℂ
  normalized : f 1 = 1
  eigen : eigensystem good c eigenval f

end

abbrev Two := ℂ × ℂ

abbrev EndTwo := Two →ₗ[ℂ] Two

structure Pullback (t b t' b' : ℂ) (e : A) (s : ℕ) [NeZero s] extends TwistSystem s e where
  T : ZMod s → EndTwo
  S : EndTwo
  algV : ∀ j, (T j (0,1)).1 ∈ A ∧ (T j (0,1)).2 ∈ A
  conjugate : S (1,0) = imageU t' b'
  natural : ∀ j, T j (imageU t b) = S (T (-j) (1,0))
  projection : ∀ w : ZMod s → ℂ, invariant w →
    eigensystem good c (fun p => χ p * eigenval p) (fourierTwist w f) →
    ∑ j, w j • T j (1,0) = (fourierTwist w f 1,0)

def Translations (t b t' b' : ℂ) (e : A) :=
  ∃ (s : ℕ) (_ : NeZero s), Nonempty (Pullback t b t' b' e s)

section
variable {U H J : Type} {I : J → Type}

structure Partition (D : ∀ j, PlaneData (I j)) (L : J → WeightLevel)
    (F : U ⊕ H → Frame) where
  label : (Σ j, I j) → U ⊕ H
  covers : Function.Surjective label
  occurs : ∀ k, ∃ j i, (D j).t i = (F k).t
  Ω : H → ℂ
  periods : ∀ h, Ω h ≠ 0
  twists : ∀ j i u, label ⟨j,i⟩ = Sum.inl u →
    ∃ e : A, e ≠ 0 ∧ Translations (F (.inl u)).t (F (.inl u)).b ((D j).t i) ((D j).slope i) e
  cm : ∀ j i h, label ⟨j,i⟩ = Sum.inr h →
    ∃ f : Frame, f.t = (D j).t i ∧ f.b = (D j).slope i ∧
      f.CMData (Ω h) ((L j).k-1) ∧ Translations f.t f.b f.t f.b (-1)

end

def projectionColumn (t b t' b' : ℂ) (e c d : A) :=
  ∃ (s : ℕ) (_ : NeZero s) (R : Pullback t b t' b' e s),
    (∑ j, twistWeights R.χ j • R.T j (0,1)) = ((c:ℂ),(d:ℂ))

section
variable {U H J : Type} {I : J → Type} {D : ∀ j, PlaneData (I j)}
    {L : J → WeightLevel} {F : U ⊕ H → Frame}

structure TestColumns (P : Partition D L F) (j : J) (c d : I j → A) : Prop where
  valid : ∀ i, Sum.elim (fun u => ∃ e : A, e ≠ 0 ∧
    projectionColumn (F (.inl u)).t (F (.inl u)).b ((D j).t i) ((D j).slope i) e (c i) (d i))
    (fun _ => projectionColumn ((D j).t i) ((D j).slope i)
      ((D j).t i) ((D j).slope i) (-1) (c i) (d i)) (P.label ⟨j,i⟩)

end

def vanishingRow {I U H : Type} [Fintype I] [DecidableEq U]
    (label : I → U ⊕ H) (h : A) (u mu nu c d : I → A) : Option U → A
  | none => h + ∑ i, u i *
      (Sum.elim (fun _ => c i / d i) (fun _ => -c i / ((2 : ℕ) : A)) (label i) * nu i - mu i)
  | some k => ∑ i, (u i * nu i) *
      (Sum.elim (fun j => Pi.single j (1 / d i)) (fun _ => 0) (label i) : U → A) k

abbrev PSLtwo := Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ

abbrev SLtwo := Matrix.SpecialLinearGroup (Fin 2) ℂ

def axis (t : ℂˣ) : Mat 2 := !![1, 0; 0, (t : ℂ)]

abbrev GLtwo := Matrix.GeneralLinearGroup (Fin 2) ℂ

def represents (m : Mat 2) (x : ℂˣ) := ∃ c : ℂ, c ≠ 0 ∧ m = c • axis x

section
variable {Γ : Type} [Group Γ]

def matchesAxis (m : Γ → Mat 2) (q : Γ →* ℂˣ) := ∀ g, represents (m g) (q g)

def closedImage (q : Γ →* ℂˣ) : Prop :=
  ∀ x : ℂˣ, (∀ P : Polynomial ℂ, (∀ g, P.eval (q g : ℂ) = 0) →
    P.eval (x:ℂ) = 0) → x ∈ Set.range q

end

def adjointWeights (k : ℕ) : Set ℤ := {-(k - 1 : ℤ),0,(k - 1 : ℤ)}

section
variable {Γ : Type} [Group Γ]

structure TorusComparison (m : Γ → Mat 2) where
  k : ℕ
  lower : 2 ≤ k
  ht : Set ℤ
  spectrum : ht = adjointWeights k
  closed : ∀ q, matchesAxis m q → closedImage q
  finite : ∀ q, matchesAxis m q → (Set.range q).Finite → ht = {0}

end

section
variable {Γ Δ U : Type} [Group Γ] [Group Δ]
  (p : U → Γ →* PSLtwo) (r : U → Δ →* PSLtwo)

def normalizes :=
  ∀ d g, ∃ g', ∀ i, p i g' = r i d * p i g * (r i d)⁻¹

end

section
open Matrix.GeneralLinearGroup
variable {Γ Δ U : Type} [Group Γ] [Group Δ]

def innerGraphs (p : U → Γ →* PSLtwo) :=
  ∀ i j (e : PSLtwo ≃* PSLtwo), (∀ g, p i g = e (p j g)) →
    ∃ v : PSLtwo, ∀ z, e z = v * z * v⁻¹

structure GaloisData (U Δ : Type) [Group Δ] where
  rho : U → Δ →* GLtwo
  proj : GLtwo →* PSLtwo
  onto : Function.Surjective proj
  fiber : ∀ g g', proj g = proj g' → ∃ c : ℂˣ, g = scalar (Fin 2) c * g'
  k : U → ℕ
  weight : ∀ i, 2 ≤ k i
  determinant : ∀ i j, k i = k j → ∀ d, det (rho i d) = det (rho j d)
  HT : (Δ →* PSLtwo) → Set ℤ
  hodge : ∀ i, HT (proj.comp (rho i)) = adjointWeights (k i)
  invariant : ∀ r s, (∃ v, ∀ d, r d = v * s d * v⁻¹) → HT r = HT s
  good : ℕ → Prop
  frob : ℕ → Δ
  a : U → ℕ → ℂ
  trace : ∀ i p, good p → (rho i (frob p)).val.trace = a i p
  dirichlet : ∀ i j v (χ : Δ →* ℂˣ), (∀ d, χ d ^ 2 = 1) →
    (∀ d, rho i d = scalar (Fin 2) (χ d) * (v * rho j d * v⁻¹)) →
    ∃ (s : ℕ) (_ : NeZero s) (ε : DirichletCharacter ℂ s), ε ^ 2 = 1 ∧
      ∀ᶠ p in Filter.atTop, good p → (χ (frob p) : ℂ) = ε (p : ZMod s)
  distinct : ∀ i j, k i = k j → ∀ (s : ℕ) (_ : NeZero s) (ε : DirichletCharacter ℂ s),
    ε ^ 2 = 1 → (∀ᶠ p in Filter.atTop, good p → a i p = ε (p : ZMod s) * a j p) → i = j

def GaloisData.projective (D : GaloisData U Δ) (i : U) := D.proj.comp (D.rho i)

end

section
variable {U H : Type} (F : U ⊕ H → Frame) (G : Set (U ⊕ H → Mat 2))

def periodOrbit :=
  ∀ g ∈ G, ∃ R : Paired, Preserves R ∧ ∀ j, paired R (F j).period ((F j).acted (g j))

end

structure Monodromy {U H : Type} (F : U ⊕ H → Frame) where
  Γ : Type
  Δ : Type
  connectedGroup : Group Γ
  fullGroup : Group Δ
  M : Γ → U ⊕ H → Mat 2
  period : periodOrbit F (Set.range M)
  invertible : ∀ g k, (M g (.inr k)).det ≠ 0
  multiplication : ∀ k g h, M (g*h) (.inr k) = M g (.inr k) * M h (.inr k)
  conjugation : ∀ g k, ∃ g', M g' (.inr k) 1 0 = M g (.inr k) 0 1
  columns : ∀ k, ∃ l Ω, (F (.inr k)).CMData Ω l
  torus : ∀ k, TorusComparison (fun g => M g (.inr k))
  chi : H → Δ → Bool
  distinct : Function.Injective chi
  action : Δ → Γ → Γ
  induced : ∀ d g k, ∃ c : ℂ, c ≠ 0 ∧
    M (action d g) (.inr k) = c • M (if chi k d then g⁻¹ else g) (.inr k)
  p : U → Γ →* PSLtwo
  projection : ∀ g i (a : SLtwo), (QuotientGroup.mk a : PSLtwo) = p i g →
    ∃ c : ℂ, c ≠ 0 ∧ M g (.inl i) = c • a.val
  openImage : ∀ i, Function.Surjective (p i)
  inner : innerGraphs p
  galois : GaloisData U Δ
  normal : normalizes p galois.projective

/-- Both first-row identities and recovery of π, separately for each sign. -/
theorem first_rows {J : Type} [Nonempty J] (L : J → WeightLevel) (a : Fourier)
    {I : J → Type} [∀ j, Fintype (I j)] (D : ∀ j, PlaneData (I j))
    (basis : ∀ j, (D j).BasisData a (L j)) (hx : expansion a)
    (zero : ∀ j, (D j).AtZero) (pole : ∀ j, (D j).AtPole 1) (s : Sign) :
    rowsField L a s true = rowsField L a s false ∧
    rowsField L sums s true = rowsField L sums s false ∧
    rowsField L sums s false = withPi (rowsField L a s false) := by
  sorry

section Lists
variable {U H J : Type} [Fintype U] [Fintype H] [DecidableEq U] [DecidableEq H]
  [Fintype J] {I : J → Type} [∀ j, Fintype (I j)]
  (L : J → WeightLevel) (a : Fourier) (D : ∀ j, PlaneData (I j))
  (basis : ∀ j, (D j).BasisData a (L j))
  (F : U ⊕ H → Frame) (P : Partition D L F) (T : Monodromy F)
  (B : Systems WeightLevel) (hr : realization a B) (ho : orbit B)

include basis P T hr ho

/-- The six degrees, pure transcendence and both intersections. -/
theorem field_degrees [Nonempty J] (hx : expansion a)
    (zero : ∀ j, (D j).AtZero) (pole : ∀ j, (D j).AtPole 1) (first : Bool) :
    FieldTable (rowsField L a .ordinary first) (rowsField L a .modified first)
      (rowsField L sums .ordinary first) (rowsField L sums .modified first)
      (Fintype.card U) (Fintype.card H) := by
  sorry

/-- Algebraic and linear independence agree for modified sums, and for
both signs together at any one fixed weight. -/
theorem sums_independence (hx : expansion a) {R : Type} [Fintype R]
    (j : R → J) (s : R → Sign) (m n : R → ℕ+)
    (hk : (∃ i, s i = .ordinary) → ∀ j j', (L j).k = (L j').k) :
    AlgebraicIndependent A (fun i => sums (L (j i)) (s i) (m i) (n i)) ↔
    LinearIndependent A (fun i => sums (L (j i)) (s i) (m i) (n i)) := by
  sorry

/-- Fonseca's prediction over the algebraic numbers with π. A singleton
list applies at every individual weight and level. -/
theorem fonseca_prediction (hk : ∀ j j', (L j).k = (L j').k)
    (j : J) (m n : ℕ+) (hn : a (L j) .ordinary m n ≠ 0) :
    Transcendental piField (a (L j) .ordinary m n) := by
  sorry

/-- Every diagonal ordinary sum is nonzero and transcendental over the joint field. -/
theorem diagonal_ordinary (hx : expansion a) (hk : ∀ j j', (L j).k = (L j').k)
    (j : J) (m : ℕ+) :
    series .ordinary (L j) m m ≠ 0 ∧
    Transcendental (joint a) (series .ordinary (L j) m m : ℂ) := by
  sorry

/-- The two algebraic projection columns exist. Every such choice works
for every pair of indices at this level and weight. -/
theorem vanishing_test (hx : expansion a) (j : J) :
    (∃ c d, TestColumns P j c d) ∧
    ∀ c d, TestColumns P j c d → ∀ m n : ℕ+,
      series .modified (L j) m n = 0 ↔
        vanishingRow (fun i => P.label ⟨j,i⟩) ((D j).H m n)
          ((D j).u n) ((D j).mu m) ((D j).nu m) c d = 0 := by
  sorry

end Lists
end OnoSums
