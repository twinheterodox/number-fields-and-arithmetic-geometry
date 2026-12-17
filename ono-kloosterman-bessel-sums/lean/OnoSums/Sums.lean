module

public import OnoSums.Transfer

@[expose] public section
noncomputable section
namespace OnoSums

open Real Finset

/-- Both signs of the Poincaré index. -/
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

/-- x is half the Bessel argument. -/
def power (ν : ℕ) (x : ℝ) (l : ℕ) : ℝ :=
  x^(ν + 2*l) / ((l.factorial : ℝ) * (l+ν).factorial)

def bessel (s : Sign) (ν : ℕ) (x : ℝ) : ℝ :=
  ∑' l : ℕ, (match s with | .modified => 1 | .ordinary => (-1 : ℝ)^l) * power ν x l

def halfArg (m n : ℕ) : ℝ := 2 * π * √((m:ℝ)*n)

def summand (s : Sign) (p : WeightLevel) (m n j : ℕ) : ℝ :=
  let c := p.N * j
  kloosterman s m n c / c * bessel s (p.k-1) (halfArg m n / c)

def series (s : Sign) (p : WeightLevel) (m n : ℕ) := ∑' j, summand s p m n (j+1)

/-- The Weil estimate for the modified sums. -/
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

end OnoSums
