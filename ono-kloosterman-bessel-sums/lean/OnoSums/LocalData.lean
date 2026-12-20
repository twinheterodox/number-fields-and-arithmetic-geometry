module

public import OnoSums.Read

@[expose] public section
noncomputable section
namespace OnoSums

open IntermediateField

/-- Coordinates in an oldform basis. Each copy of a primitive plane
uses the same comparison coordinates. The columns λ and c belong to
the two cusp forms P_m and P_{-m} - H_m, respectively. -/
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

variable {I : Type} [Fintype I]

namespace PlaneData
variable (d : PlaneData I)

def param : Sign → I → ℂ
  | .ordinary => d.t
  | .modified => d.slope

def cusp : Sign → ℕ+ → I → ℂ
  | .ordinary => d.pos
  | .modified => d.corr

def offset : Sign → ℕ+ → ℕ+ → A
  | .ordinary => fun _ _ => 0
  | .modified => d.H

def extra (s : Sign) (m n : ℕ+) : A :=
  d.offset s m n - match s with
    | .ordinary => if m = n then 1 else 0
    | .modified => 0

/-- The pairing in the transported basis. -/
def pair (x : I → ℂ) (i : I) : ℂ := row (d.M i) x

/-- Input identities before solving for either family. Q is the
normalized Petersson right hand side. The last two equations compare
the V and U coordinates of the Betti conjugacy formula. -/
structure Comparison (a : Fourier) (p : WeightLevel) : Prop where
  scale : ∀ i, d.t i ≠ 0
  nondegenerate : Function.Injective d.pair
  orthogonal : ∀ i j, d.M i j ≠ 0 → d.t i = d.t j ∧ d.slope i = d.slope j
  first : ∀ i, ∃ j, d.t i = d.t j ∧ d.slope i = d.slope j ∧ d.Q 1 j ≠ 0
  separate : Separates d.u
  coefficients : ∀ s (m n : ℕ+), a p s m n =
    (d.offset s m n : ℂ) + row (d.u n) (d.cusp s m)
  petersson : ∀ m i, (d.Q m i : ℂ) = -d.pair (fun j => d.pos m j / d.t j) i
  bettiV : ∀ m i, (d.nu m i : ℂ) = -(d.pos m i / d.t i)
  bettiU : ∀ m i, (d.mu m i : ℂ) + d.corr m i =
    -(d.slope i * (d.pos m i / d.t i))

end PlaneData
end OnoSums
