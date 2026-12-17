module

public import MockCoefficients.ThetaMass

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

open Minors Arithmetic
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι]
variable {w d m q : ℕ} {ρ : ℂ} {F G : ℂ → ℂ} {σ : K →+* ℂ} {f : PowerSeries K}

theorem aux_mass (hw : w ≠ 0) (hρ : 0 < ‖ρ‖) (hl : ‖ρ‖ < 1)
    (h : Maass M r F G) (c : CuspData w d F G)
    (hf : ∀ n, σ (PowerSeries.coeff n f) =
      inverseBolCoeff w d 0 (deplete d q (multiplied w d r F G)) n)
    (a b j : ι → ℕ) (hj : ∀ i, j i ≤ m) (s : ℕ) :
    ∃ V : ℝ, 0 < V ∧ ∀ (L : ℕ) (τ : K →+* ℂ) (i : ι × Fin (L+1)),
      Mass τ ρ (auxRows hw a b j s d m L f i) (growthBase ρ w ^ L * V) := by
  have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  have h₁ : ∀ n : ℕ, n ≠ 0 → ‖ρ^n‖ < 1 := by
    intro n hn
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hl hn
  have h₂ : ∀ n : ℕ, 0 < ‖ρ^n‖ := by
    intro n
    rw [norm_pow]
    exact pow_pos hρ n
  obtain ⟨U,hU,hu⟩ := uniform_mass (ρ := ρ^w) (Prod.fst : (K →+* ℂ) × ι → _)
    (fun i => basicFactor K (a i.2) (b i.2) s)
    (fun i => basic_disk i.1 (h₂ w) (h₁ w hw) _ _ _)
  obtain ⟨B,hB,hb⟩ := uniform_mass (ρ := ρ^2) (id : (K →+* ℂ) → _)
    (fun _ => f) (fun τ => primitive_disk h c hf τ (h₂ 2) (h₁ 2 (by decide)))
  have hUp : 0 < U := lt_of_lt_of_le zero_lt_one hU
  have hBp : 0 < B := lt_of_lt_of_le zero_lt_one hB
  refine ⟨U * B^m,by positivity,?_⟩
  intro L τ i
  have ha := mass_weight τ hw hl (Nat.le_of_lt_succ i.2.isLt) (hu (τ,i.1)) (d*(m-j i.1))
  have hm := ((hb τ).reindex (NeZero.ne 2)).pow (j i.1)
  rw [← mul_assoc]
  exact ha.mul (hm.mono (pow_le_pow_right₀ hB (hj i.1)))

end Monodromy
end MockCoefficients
