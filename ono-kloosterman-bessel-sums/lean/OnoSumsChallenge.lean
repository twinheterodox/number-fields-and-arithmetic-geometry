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
