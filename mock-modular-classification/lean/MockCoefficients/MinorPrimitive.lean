module

public import MockCoefficients.MinorTransfer

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function Matrix Module
open scoped Classical

open Arithmetic Jet Real
variable {I J K : Type} [Fintype I] [Nonempty I] [Fintype J] [Field K] [NumberField K]
variable {w d q D X r C e k : ℕ} {a : ℕ → ℂ} {δ U : ℝ}

def products (g : I → PowerSeries K) (f : PowerSeries K) (j : I → ℕ) (i : I) :=
  g i * f ^ j i

theorem primitive_lower (σ : K →+* ℂ) {f : PowerSeries K}
    (hf : ∀ n, σ (PowerSeries.coeff n f) = inverseBolCoeff w d 0 (deplete d q a) n)
    (h : Denom.ClearsFull (integralNeg w d a) (integralPos w d a) X D)
    (g : I → PowerSeries K) (hg : ∀ i, Cleared (X+d) C (g i)) (j : I → ℕ) (hj : ∀ i, j i ≤ r)
    (hM : LinearIndependent K (table (X+d) (products g f j)).row)
    (W : J → PowerSeries K) (hk : Fintype.card J + k ≤ Fintype.card I)
    (happ : ∀ i, ∃ R : PowerSeries K, Cleared (X+d) 1 R ∧
      cut (X+d) (((C * D ^ r:ℕ):K) • products g f j i - (q:K)^e • R) ∈
        Submodule.span K (Set.range (cut (X+d) ∘ W)))
    (hc : 0 < C) (hr : 0 < r) (hq : 0 < q) (hu : 0 < U)
    (hb : ∀ τ : K →+* ℂ, ∀ i, ∀ n ≤ X+d, ‖τ (PowerSeries.coeff n (products g f j i))‖ ≤ U)
    (he : Fintype.card I * (log C + r * (δ * X)) + log (Nat.factorial (Fintype.card I)) +
      Fintype.card I * log U ≤ (e:ℝ) * k * log q) : δ * X ≤ log D := by
  have hD (i : I) : Cleared (X+d) (C * D ^ r) (products g f j i) :=
    cleared_rows (cleared_primitive σ hf h) (hg i) (hj i)
  have hcut := close_cut W hD hk happ
  exact lower_from_rows hcut hM h.1.1 hc hr hq hu
    (fun τ i n => hb τ i n.val (Nat.le_of_lt_succ n.isLt)) he

end Minors
end MockCoefficients
