module

public import MockCoefficients.WronskianBridge

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Arcs Jet Monodromy Minors UpperHalfPlane CongruenceSubgroup
open scoped Matrix MatrixGroups Modular ModularForm

variable {Γ : Subgroup Change} [Γ.FiniteIndex] {r w C d q : ℕ}
variable {D : Change → ℂ} {K : Type} [Field K]
variable {H : ℂ → ℂ} {f : PowerSeries K} {σ : K →+* ℂ}

def WindowGrowth (σ : K →+* ℂ) (r : ℕ) (H : ℂ → ℂ) :=
  ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ (L : ℕ) (c : Window r m × Fin (L+1) → K) (g : Change),
    OnStrips (-B) (contractRows σ c (windows H r m L) ∣[((6*(r*(4*m))+2*L:ℕ):ℤ)] g)

theorem multiplicity (hw : w ≠ 0) (hΓ : Γ ≤ Gamma 4) (ht : Tracked Γ r D H)
    (hi : ∀ z ∈ regularPoints, IndependentAt Γ (periods thetaSquare thetaCoord) H z)
    (hf : FourierAt w d H (fun n => σ (PowerSeries.coeff n (removed q d f))))
    (hg : WindowGrowth σ r H) (hC : 2*w*Γ.index ≤ C) :
    Multiplicity hw r d q C f := by
  intro m _
  obtain ⟨B,hb,hg'⟩ := hg m
  obtain ⟨U,hU⟩ := threshold (Nat.pos_of_ne_zero hw) (2*(d*(4*m))) _ (r*(4*m)) _ B
    (capacity_budget Γ w r m hC)
  refine ⟨U,fun L X hX => ?_⟩
  have hp (i : Window r m × Fin (L+1)) :
      Profile Γ (6*(r*(4*m))+2*L) r (r*(4*m)) (4*m) D (windows H r m L i) := by
    apply panel_profile hΓ ht _ (height_bound i.1) (Nat.le_of_lt_succ i.2.isLt)
    rw [window_weight,← Nat.mul_add,Nat.sub_add_cancel (height_bound i.1)]
  exact table_independent (windows_expand hw hf) (windows_independent H hΓ hi r m L)
    (fun _ => panel_lifts (holo_analytic (fun _ hz => hf.holo hz)) _ _ _ _ _ _)
    hp hb (hg' L) (hU L (X+d) (hX.trans (Nat.le_add_right _ _)))

end Wronskian
end MockCoefficients
