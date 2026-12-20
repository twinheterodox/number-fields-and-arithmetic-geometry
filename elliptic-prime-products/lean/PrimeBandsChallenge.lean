module
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace PrimeBands
open MeasureTheory Real Set

/-- The positive product, its normalization at each center, and the successive
values of the arithmetic step function S between integer logarithms. -/
structure Data where
  product : ℝ → ℝ
  positive : ∀ x > 0, 0 < product x
  normal : ℕ → ℝ
  norm_pos : ∀ q : ℕ, 0 < q → 0 < normal q
  constant : ℝ
  step : ℕ → ℝ
  start : step 1 = 0
  trace : ℕ → ℤ
  jump : ∀ p : ℕ, p.Prime →
    step p - step (p-1) = -(trace p : ℝ) * log p / p

def orient (s : Bool) (x : ℝ) := if s then x else -x

def profile (E : Data) (t : ℝ) :=
  E.step ⌊exp t⌋₊ - E.constant - log (1 - exp (-t))

/-- On the reflected side, orient the measurement back towards increasing |t|. -/
def observed (E : Data) (q : ℕ) (s : Bool) (t : ℝ) :=
  orient s (q * log (E.product (exp (q + orient s t)) / E.normal q))

def residual (E : Data) (q : ℕ) (s : Bool) (t : ℝ) :=
  observed E q s t - profile E t

def primes (M : ℕ) := (Finset.range (M+1)).filter Nat.Prime
def radius (M : ℕ) : ℝ := 1 / (4 * M)
def widths (M : ℕ) := Ioc (radius M / 2) (radius M)

/-- A window bound on the positive coordinate for one of the two signs.
Only the intervals used to read the product are needed. -/
def Window (M : ℕ) (d : ℝ → ℝ) (B : ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → b ≤ log M + radius M → b - a ≤ 1 →
    IntegrableOn (fun t => d t ^ 2) (Ioc a b) ∧ (∫ t in Ioc a b, d t ^ 2) ≤ B

def energy (M : ℕ) (d : ℝ → ℝ) (v : ℝ) :=
  ∑ p ∈ primes M, ((p : ℝ) / log p)^2 *
    (d (log p + v)^2 + d (log p - v)^2)

/-- The logarithm of the product on a band with center exp(q) p^(±1). -/
def reading (E : Data) (q : ℕ) (s : Bool) (p : ℕ) (v : ℝ) :=
  let z := exp q * (if s then (p : ℝ) else (p : ℝ)⁻¹)
  (-(p : ℝ)) * q / log p * log (E.product (z * exp v) / E.product (z * exp (-v)))

def Accurate {n : ℕ} (C : Fin n → Data) (M q : ℕ) (δ v : ℝ) : Prop :=
  ∀ i s, ∀ p ∈ primes M,
    |reading (C i) q s p v - ((C i).trace p : ℝ)| ≤ 2*δ + 6 / M ∧
    round (reading (C i) q s p v) = (C i).trace p

open Filter
open scoped Topology ComplexConjugate ENNReal

/-- The two normalizations in the manuscript. -/
def ratio (P : ℝ → ℝ) (C : ℝ) (r : ℕ) (x : ℝ) : ℝ :=
  P x / (C * log x ^ r)

def translated (P : ℝ → ℝ) (C : ℝ) (r : ℕ) (q t : ℝ) : ℝ :=
  q * log (P (exp (q+t)) / (C * q ^ r))

def SqBound (f : ℝ → ℝ) (a b B : ℝ) : Prop :=
  IntegrableOn (fun t => f t ^ 2) (Ioc a b) ∧ (∫ t in Ioc a b, f t ^ 2) ≤ B

def UnitBound (f : ℝ → ℝ) (B : ℝ) : Prop :=
  ∀ a b : ℝ, b - a ≤ 1 → SqBound f a b B

def eps (T : ℝ) := log T / √T

def signedRatio (R : ℝ → ℝ) (b : Bool) (x : ℝ) :=
  if b then R x else (R x)⁻¹

/-- Pair the positive and negative ordinates. -/
def primitive (γ y : ℝ) :=
  2 * (sin (γ*y) / γ - cos (γ*y)) / (1 + γ^2)

def harmonic (γ y : ℝ) := 2 * primitive γ (y + log 2) - primitive γ y

def correction (γ : ℕ → ℝ) (y : ℝ) := ∑' i, harmonic (γ i) y

def wave (γ y : ℝ) := 2 * sin (γ*y) / γ

def truncation (γ : ℕ → ℝ) (s : Finset ℕ) (y : ℝ) := ∑ i ∈ s, wave (γ i) y

def phase (γ y : ℝ) := Complex.exp (↑(γ*y) * Complex.I)

/-- The individual signed-ordinate summand in the second asymptotic.
Here y = log X, so the two phases are 2^(iγ) and X^(iγ). -/
def term (γ y : ℝ) : ℂ :=
  ((2*phase γ (log 2) - 1) / (γ * Complex.I * (1 + γ * Complex.I))) * phase γ y

/-- Both asserted bounds and all three claims about the oscillatory term. -/
def MeanLaw (R : ℝ → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ s : ℝ, 1 ≤ s → s < 2*π →
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop, ∀ b : Bool,
      IntegrableOn (fun x => |signedRatio R b x-1| ^ s) (Ioc X (2*X)) ∧
      ((∫ x in Ioc X (2*X), |signedRatio R b x-1| ^ s) / X) ^ (1/s) ≤ K / log X) ∧
  (∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℝ in atTop, IntegrableOn R (Ioc X (2*X)) ∧
      |(∫ x in Ioc X (2*X), R x) / X - 1 - correction γ (log X) / log X| ≤ D / (log X)^2) ∧
  (∀ y : ℝ, Summable (fun i => ‖term (γ i) y‖ + ‖term (-γ i) y‖) ∧
    (∑' i, term (γ i) y) + (∑' i, term (-γ i) y) = ↑(correction γ y)) ∧
  ¬ ∃ c, ∀ y, correction γ y = c

def weight (d : ℝ) := 1 / (1 + d^2)

/-- Upper bound from the real part of the logarithmic derivative on the
line Re s = 2. Only a finite subset of the positive ordinates is needed. -/
structure Ordinates (γ : ℕ → ℝ) where
  pos : ∀ i, 0 < γ i
  J : ℝ → Finset ℕ
  mem : ∀ i x, i ∈ J x ↔ γ i ≤ exp x
  C : ℝ
  nonneg : 0 ≤ C
  poisson : ∀ (s : Finset ℕ) (u : ℝ), ∑ i ∈ s, weight (u - γ i) ≤ log (2+|u|)+C

def cosTerm (w t : ℝ) := 2*(1-cos (w*t))/w^2

def integrated (γ : ℕ → ℝ) (t : ℝ) := ∑' i, cosTerm (γ i) t

/-- A coefficient is indexed by the prime power itself and vanishes elsewhere. -/
def steps (c : ℕ → ℝ) (m : ℕ) := ∑ j ∈ Finset.Icc 2 m, c j

def ramp (c : ℕ → ℝ) (t : ℝ) :=
  ∑ j ∈ Finset.Icc 2 ⌊exp t⌋₊, c j * (t - log j)

def gammaTerm (n : ℕ) (t : ℝ) := (1 - exp (-t)^(n+1)) / (n+1:ℝ)^2

def gammaSum (t : ℝ) := ∑' n, gammaTerm n t

/-- The real integrated formula (Suzuki, §3.1 and Theorem 4.1) in degree
two with gamma factor Γ(s+1/2) after moving the center to 1/2. -/
def IntegratedIdentity (γ c : ℕ → ℝ) (r : ℕ) (B : ℝ) : Prop :=
  ∀ t > 0, (r:ℝ)/2*t^2 + integrated γ t = ramp c t - B*t + gammaSum t

def logSum (c : ℕ → ℝ) (y : ℝ) := steps c ⌊exp y⌋₊

/-- Exceptional set in the log coordinate. This is the qualitative
prime-product input, without any rate of convergence. -/
def OffExceptional (R : ℝ → ℝ) : Prop :=
  ∃ S : Set ℝ, MeasurableSet S ∧ volume S < ⊤ ∧
    Tendsto (fun t => R (exp t)) (atTop ⊓ 𝓟 Sᶜ) (𝓝 1)

/-- The conductor and the local traces. At good primes the point count is
p + 1 - a(p). Bad traces need no bound for the good-prime product. -/
structure LocalData where
  N : ℕ
  trace : ℕ → ℤ
  hasse : ∀ p : ℕ, p.Prime → ¬ p ∣ N → |(trace p : ℝ)| ≤ 2 * √p

namespace LocalData
def factor (E : LocalData) (p : ℕ) : ℝ :=
  if p.Prime ∧ ¬ p ∣ E.N then ((p:ℝ) + 1 - E.trace p) / p else 1

def product (E : LocalData) (x : ℝ) : ℝ :=
  ∏ p ∈ Finset.range (⌊x⌋₊+1), E.factor p

def quadratic (E : LocalData) (p : ℕ) :=
  if p.Prime ∧ ¬ p ∣ E.N then (2 - (E.trace p:ℝ)^2 / p)*log p else 0

def second (E : LocalData) (p : ℕ) := E.quadratic p / p

/-- Coefficient data from the elliptic Euler factors. The remaining
coefficients are supported on powers with exponent ≥ 3 and bad squares. -/
structure Euler (E : LocalData) (c : ℕ → ℝ) : Prop where
  conductor : 0 < E.N
  prime : ∀ p : ℕ, p.Prime → c p = -(E.trace p:ℝ)*log p / p
  square : ∀ p : ℕ, p.Prime → ¬ p ∣ E.N → c (p^2) = E.second p
  support : ∀ n ≥ 2, c n ≠ 0 → ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ n = p^k
  size : ∀ n ≥ 2, |c n| ≤ 2 * log n / √n

/-- Effective PNT for the fixed logarithmic derivative. -/
def PNT (d : ℕ → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ t ≥ (1:ℝ), |logSum d t - exp t| ≤ K * exp t / t^2

/-- Rankin–Selberg local coefficients in the unitary normalization. -/
structure Rankin (E : LocalData) (d : ℕ → ℝ) : Prop where
  prime : ∀ p : ℕ, p.Prime → ¬ p ∣ E.N → d p = (E.trace p:ℝ)^2 / p * log p
  support : ∀ n ≥ 2, d n ≠ 0 → ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ n = p^k
  size : ∀ n ≥ 2, |d n| ≤ 4 * log n

/-- Classical von Mangoldt coefficients. -/
structure ClassicalCoeff (d : ℕ → ℝ) : Prop where
  prime : ∀ p : ℕ, p.Prime → d p = log p
  support : ∀ n ≥ 2, d n ≠ 0 → ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ n = p^k
  size : ∀ n ≥ 2, |d n| ≤ log n

end LocalData

def badProduct (E : LocalData) :=
  ∏ p ∈ (primes E.N).filter (fun p => p ∣ E.N), (1-(E.trace p:ℝ)/p)

def goldfeld (E : LocalData) (r : ℕ) (leading : ℝ) :=
  √2 * exp (r * eulerMascheroniConstant) / (leading * badProduct E)

def shift (E : LocalData) := eulerMascheroniConstant - log (√E.N/(2*π))

/-- Analytic and local input for one curve. Each of the three coefficient
sequences is constrained separately. No quantitative estimate for the
partial product, its translates or its moments is included. -/
structure Inputs where
  E : LocalData
  rank : ℕ
  leading : ℝ
  pos : 0 < goldfeld E rank leading
  γ : ℕ → ℝ
  ordinates : Ordinates γ
  c : ℕ → ℝ
  Λ : ℕ → ℝ
  d : ℕ → ℝ
  euler : E.Euler c
  integrated : IntegratedIdentity γ c rank (shift E)
  classicalCoeff : LocalData.ClassicalCoeff Λ
  rankin : E.Rankin d
  pnt : LocalData.PNT Λ
  rankinPnt : LocalData.PNT d
  qualitative : OffExceptional (ratio E.product (goldfeld E rank leading) rank)

namespace Inputs
variable (F : Inputs)
def C := goldfeld F.E F.rank F.leading

def R := ratio F.E.product F.C F.rank

end Inputs

/-- The actual half-open interval of primes used by a band reading. -/
def primeBand (q p : ℕ) (s : Bool) (v : ℝ) : Set ℝ :=
  let z := exp q * (if s then (p : ℝ) else (p : ℝ)⁻¹)
  Ioc (z * exp (-v)) (z * exp v)

def Layout (Q : Finset ℕ) (M : ℕ) (v X : ℝ) : Prop :=
  (∀ q ∈ Q, ∀ p ∈ primes M, ∀ s, primeBand q p s v ⊆ Iio X) ∧
  ∀ q ∈ Q, ∀ r ∈ Q, ∀ p ∈ primes M, ∀ l ∈ primes M, ∀ s b,
    (q,p,s) ≠ (r,l,b) → Disjoint (primeBand q p s v) (primeBand r l b v)

/-- Signed relative error, in units of 1/log x. -/
def Cross (R : ℝ → ℝ) (s : Bool) (x η : ℝ) : Prop :=
  0 < log (log (log x)) ∧ 0 < orient s (R x-1) ∧
  |orient s (R x-1)*log x - log (log (log x))| ≤ η * log (log (log x))

def Triple (X : ℝ) := log (log (log X))

def Crossings {n : ℕ} (F : Fin n → Inputs) (X η t : ℝ) (Q : Finset ℕ) : Prop :=
  0 < t ∧ exp ((1-η)*log (log X)) ≤ Q.card ∧
  ∀ q ∈ Q, 0 < q ∧ exp (√(log X)) ≤ exp (q-t) ∧ exp (q-t) < exp (q+t) ∧
    exp (q+t) ≤ X ∧ exp (q+t)/exp (q-t)-1 ≤ 8*Triple X^6/log (log X) ∧
    ∀ i s, Cross (F i).R s (exp (q + orient s t)) η

def bandValue (E : LocalData) (q p : ℕ) (s : Bool) (v : ℝ) :=
  let z := exp q * (if s then (p : ℝ) else (p : ℝ)⁻¹)
  (-(p : ℝ)) * q / log p * log (E.product (z * exp v) / E.product (z * exp (-v)))

def Recovered {n : ℕ} (F : Fin n → Inputs) (M q : ℕ) (v : ℝ) : Prop :=
  ∀ i s, ∀ p ∈ primes M, round (bandValue (F i).E q p s v) = (F i).E.trace p

def Both {n : ℕ} (F : Fin n → Inputs) (M : ℕ) (X η : ℝ) : Prop :=
  ∃ t : ℝ, ∃ v ∈ Icc (radius M / 2) (radius M), ∃ Q : Finset ℕ,
    Crossings F X η t Q ∧ Layout Q M v X ∧
    ∀ q ∈ Q, Recovered F M q v ∧
      volume {w ∈ Icc (radius M / 2) (radius M) | ¬ Recovered F M q w} ≤
        ENNReal.ofReal (radius M / 2 * η)

/-- Weighted integral on the entire range of widths for one curve and one sign. -/
theorem weighted_budget {M : ℕ} {B : ℝ} {d : ℝ → ℝ} (hM : 2 ≤ M)
    (hB : 0 ≤ B) (hw : Window M d B) :
    IntegrableOn (energy M d) (widths M) ∧
    (∫ v in widths M, energy M d v) ≤ 96 * ((M:ℝ) / log M)^2 * B := by
  sorry

/-- The same offset reads both sides of the singularity for many centers. -/
theorem common_offsets {n : ℕ} (C : Fin n → Data) (Q : Finset ℕ) {h B δ ρ : ℝ}
    (hh : 0 < h) (hs : 2*h ≤ 1/4) (hd : 0 < δ)
    (cost : 2 * n * B ≤ h * ρ * δ^2)
    (bound : ∀ q ∈ Q, ∀ i s,
      IntegrableOn (fun t => residual (C i) q s t ^ 2) (Ioc h (2*h)) ∧
      (∫ t in Ioc h (2*h), residual (C i) q s t ^ 2) ≤ B) :
    ∃ t ∈ Ioc h (2*h), ∃ R ⊆ Q, (1-ρ) * (Q.card:ℝ) ≤ R.card ∧
      ∀ q ∈ R, ∀ i s,
      |observed (C i) q s t - (log (1/t) - (C i).constant)| ≤ δ + 2*h := by
  sorry

/-- One width recovers all the traces at many centers. The last bound also
controls the measure of failing widths separately at every original center. -/
theorem common_width {n : ℕ} (C : Fin n → Data) (Q : Finset ℕ) {M : ℕ}
    {B δ ρ : ℝ} (hM : 2 ≤ M) (hq : ∀ q ∈ Q, 0 < q) (hB : 0 ≤ B) (hd : 0 < δ)
    (margin : 2*δ + 6 / M < (1:ℝ)/2)
    (cost : 2 * n * (96 * ((M:ℝ) / log M)^2 * B) ≤ radius M / 2 * ρ * δ^2)
    (bound : ∀ q ∈ Q, ∀ i s, Window M (residual (C i) q s) B) :
    (∃ v ∈ widths M, ∃ R ⊆ Q, (1-ρ) * (Q.card:ℝ) ≤ R.card ∧
      ∀ q ∈ R, Accurate C M q δ v) ∧
    ∀ q ∈ Q, volume {v ∈ widths M | ¬ Accurate C M q δ v} ≤
      ENNReal.ofReal (radius M / 2 * ρ) := by
  sorry

theorem simultaneous_crossings {n : ℕ} (F : Fin n → Inputs) :
    ∀ η : ℝ, 0 < η → η ≤ 1/4 →
      (∀ᶠ X : ℝ in atTop, ∃ t : ℝ, ∃ Q : Finset ℕ, Crossings F X η t Q) ∧
      ∀ A : ℝ, ∃ x y : ℝ, A < x ∧ x < y ∧ y/x-1 ≤ η ∧
        ∀ i, Cross (F i).R false x η ∧ Cross (F i).R true y η := by
  sorry

theorem trace_recovery {n : ℕ} (F : Fin n → Inputs) (M : ℝ → ℕ)
    (hg : Tendsto M atTop atTop)
    (hs : Tendsto (fun X => (M X:ℝ)^3*Triple X/log (log X)) atTop (𝓝 0)) :
    ∀ η : ℝ, 0 < η → η ≤ 1/4 → ∀ᶠ X : ℝ in atTop, Both F (M X) X η := by
  sorry

theorem translated_product (F : Inputs) :
    ∃ U : ℝ → ℝ, Measurable U ∧
    (∃ A : ℝ, 0 ≤ A ∧ ∀ x ≥ (1:ℝ), UnitBound
      (fun y => U y - truncation F.γ (F.ordinates.J x) y) (A*x^2/exp x)) ∧
    ∀ D ≥ (0:ℝ), ∃ B : ℝ, 0 ≤ B ∧ ∀ T : ℝ, 0 < T → 1 ≤ log T →
      ∀ q : ℕ, 2*T ≤ q →
      (∀ a : ℝ, SqBound (fun t => U (q+t) - U t) a (a+1) (D * eps T^2)) →
      ∀ a b : ℝ, -log T ≤ a → b ≤ log T → b-a ≤ 1 →
        SqBound (fun t => translated F.E.product F.C F.rank q t - (U t + F.rank*t))
          a b (B * eps T^2) := by
  sorry

theorem dyadic_means (F : Inputs) : MeanLaw F.R F.γ := by
  sorry

end PrimeBands
