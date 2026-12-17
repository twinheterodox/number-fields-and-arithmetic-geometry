module

public import MockCoefficients.ThetaBounds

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

open Minors Arithmetic Real Filter
variable {K ι : Type} [Field K] [Fintype ι] [Nonempty ι]
variable {w d m s q : ℕ} {ρ : ℂ} {F G : ℂ → ℂ} {σ : K →+* ℂ} {f : PowerSeries K}

def Approximation {I : Type} [Fintype I] (P : I → PowerSeries K) (X D q e k : ℕ) :=
  ∃ (t : ℕ) (W : Fin t → PowerSeries K), t+k ≤ Fintype.card I ∧
    ∀ i, ∃ R : PowerSeries K, Cleared X 1 R ∧
      cut X ((D:K) • P i - (q:K)^e • R) ∈ Submodule.span K (Set.range (cut X ∘ W))

theorem Approximation.close {I : Type} [Fintype I] {P : I → PowerSeries K}
    {X D e k : ℕ} (h : Approximation P X D q e k) (hc : ∀ i, Cleared X D (P i)) :
    CloseRows (table X P) D q e k := by
  obtain ⟨t,W,hk,hW⟩ := h
  exact close_cut W hc (by simpa using hk) hW

def Estimates (hw : w ≠ 0) (a b j : ι → ℕ) (s d m q X : ℕ) (f : PowerSeries K)
    (u : ℕ → ℂ) (μ γ α : ℝ) :=
  ∃ (L e k : ℕ), (L:ℝ) ≤ μ * X + γ ∧
    Fintype.card (ι × Fin (L+1)) ≤ X+d+1 ∧
    Fintype.card (ι × Fin (L+1)) * (α * X) ≤ (e:ℝ) * k * log q ∧
    LinearIndependent K (table (X+d) (auxRows hw a b j s d m L f)).row ∧
    ∀ D, Denom.ClearsFull (integralNeg w d u) (integralPos w d u) X D →
      Approximation (auxRows hw a b j s d m L f) (X+d) (D^m) q e k

variable [NumberField K]

theorem lower_depleted (hw : w ≠ 0) (hρ : 0 < ‖ρ‖) (hl : ‖ρ‖ < 1)
    (h : Maass M r F G) (c : CuspData w d F G)
    (hf : ∀ n, σ (PowerSeries.coeff n f) =
      inverseBolCoeff w d 0 (deplete d q (multiplied w d r F G)) n)
    {a b j : ι → ℕ} (hj : ∀ i, j i ≤ m) (hm : 0 < m) (hq : 0 < q)
    {μ γ α : ℝ} (hgap : μ * log (growthBase ρ w) - log ‖ρ‖ < α)
    (hs : ∀ᶠ X : ℕ in atTop, Estimates hw a b j s d m q X f (multiplied w d r F G) μ γ α) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℕ in atTop, ∀ D,
      Denom.ClearsFull (integralNeg w d (multiplied w d r F G))
        (integralPos w d (multiplied w d r F G)) X D → δ * X ≤ log D := by
  obtain ⟨β,hβ,hβα⟩ := exists_between hgap
  obtain ⟨V,hV,hv⟩ := aux_mass hw hρ hl h c hf a b j hj s
  obtain ⟨δ,hδ,hd⟩ := margin d 1 hm hβα
  have hB := base_ge hw hl
  have hp : 0 < growthBase ρ w := lt_of_lt_of_le zero_lt_one hB
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hs,hd,radius_slope (γ := γ) hρ hB hV d hβ] with X hx hd' hu
  obtain ⟨L,e,k,hL,ht,he,hM,happ⟩ := hx
  intro D hD
  let U := growthBase ρ w ^ L * V / ‖ρ‖^(X+d)
  have hU : 0 < U := by unfold U; positivity
  have hc := (happ D hD).close
    (aux_cleared (cleared_primitive σ hf hD) hw a b j hj s d L)
  rw [← one_mul (D^m)] at hc
  exact lower_from_rows hc hM hD.1.1 one_pos hm hq hU
    (fun τ i n => (hv L τ i).coeff_bound hρ hl.le (Nat.le_of_lt_succ n.isLt))
    ((hd' _ Fintype.card_pos ht U (hu L hL)).trans he)

end Monodromy
end MockCoefficients
