module

public import MockCoefficients.ThetaAuxiliary
public import MockCoefficients.ThetaOrbit

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Monodromy
open Polynomial Finset Function
open scoped Classical

open Arcs Jet CongruenceSubgroup
open OAI.NumberTheory.Transcendence.MumfordTate.CForms
open scoped Matrix MatrixGroups Modular ModularForm

variable {M r : ℕ} {Γ : Subgroup Change} {A : Change → TensorIndex r → ℂ}

open Minors UpperHalfPlane
variable {w m s d L : ℕ} {K ι : Type} [Field K]

def auxFactors (K : Type) [Field K] (hw : w ≠ 0) (a b j : ι → ℕ) (s d m L : ℕ)
    (i : ι × Fin (L+1)) :=
  weightSeries K hw (a i.1) (b i.1) s i.2.val L (d*(m-j i.1))

def auxRows (hw : w ≠ 0) (a b j : ι → ℕ) (s d m L : ℕ) (f : PowerSeries K) :=
  products (auxFactors K hw a b j s d m L) (PowerSeries.expand 2 (NeZero.ne 2) f) (j ∘ Prod.fst)

theorem aux_independent [Fintype ι] {σ : K →+* ℂ} {f : PowerSeries K} {H : ℂ → ℂ}
    (hf : FourierAt w d H (fun n => σ (PowerSeries.coeff n f)))
    {a b j : ι → ℕ} (hi : Injective fun i => (a i,b i,j i))
    (hb : ∀ i, b i ≤ s) (hj : ∀ i, j i ≤ m) (hw : w ≠ 0)
    (hΓ : Γ ≤ Gamma 4)
    (h : ∀ z ∈ regularPoints, IndependentAt Γ (periods thetaSquare thetaCoord) H z) (L : ℕ) :
    LinearIndependent K (auxRows hw a b j s d m L f) := by
  apply expansions_independent (σ := σ) (t := commonParam w)
    (A := auxRows hw a b j s d m L f)
    (fun i => aux_expands hf hw (a i.1) (b i.1) s i.2.val L m (j i.1))
  apply orbit_independent (m := L+1) hi hΓ h (overall_ne w d m s L)
  intro i z hz
  exact aux_identity w d (a i.1) (hb _) (Nat.le_of_lt_succ i.2.isLt) (hj _) H z hz

theorem aux_cleared [CharZero K] {D X : ℕ} {f : PowerSeries K}
    (hf : Cleared X D f) (hw : w ≠ 0) (a b j : ι → ℕ) (hj : ∀ i, j i ≤ m)
    (s d L : ℕ) (i : ι × Fin (L+1)) : Cleared X (D^m) (auxRows hw a b j s d m L f i) := by
  have he := cleared_rows (hf.reindex (NeZero.ne 2))
    (weight_integral hw (a i.1) (b i.1) s i.2.val L (d*(m-j i.1)) X) (hj i.1)
  rw [one_mul] at he
  exact he

end Monodromy
end MockCoefficients
