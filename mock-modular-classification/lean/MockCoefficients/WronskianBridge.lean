module

public import MockCoefficients.WronskianAnalytic

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Arcs Jet Monodromy Minors UpperHalfPlane CongruenceSubgroup
open scoped Matrix MatrixGroups Modular ModularForm

variable {Γ : Subgroup Change} [Γ.FiniteIndex] {s m k r w X e A d q : ℕ}
variable {D : Change → ℂ} {I K : Type} [Fintype I] [Field K]
variable {H : ℂ → ℂ} {f : PowerSeries K} {F : ℍ → ℂ} {σ : K →+* ℂ}

def capacity (Γ : Subgroup Change) (s m : ℕ) := Γ.index * Fintype.card (Slots s m)

theorem profile_bound (h : Profile Γ k r s m D F) (hl : Lifts F)
    {B x : ℝ} (hb : 0 ≤ B) (hg : ∀ g : Change, OnStrips (-B) (F ∣[(k:ℤ)] g))
    (hd : OnStrips x F) (hv : (capacity Γ s m:ℝ) * (k+2*(capacity Γ s m:ℝ)) + 1 ≤
      12 * (x - (capacity Γ s m:ℝ) * B)) :
    F = 0 := by
  obtain ⟨b,hb'⟩ := h.span
  have hh := fun g : Change => hl.slash g k
  unfold Lifts at hh
  choose lift ha he using hh
  have h₁ (g : Change) : OnStrips (-B) (restrictH (lift g)) := by rw [he]; exact hg _
  have h₂ : OnStrips x (restrictH (lift 1)) := by
    rw [he,SlashAction.slash_one]
    exact hd
  by_contra hn
  exact (truncation_bound hn b hb' lift ha he hb (fun g => (h₁ g).iterated (ha g))
    (h₂.iterated (ha 1))).not_ge hv

theorem table_independent {V : I → PowerSeries K} {P : I → ℍ → ℂ}
    (hv : ∀ i, Expands σ (commonParam w) (V i) (fun z => commonParam w z ^ e * P i z))
    (hi : LinearIndependent ℂ P) (hl : ∀ i, Lifts (P i)) (hp : ∀ i, Profile Γ k r s m D (P i))
    {B : ℝ} (hb : 0 ≤ B) (hg : ∀ (c : I → K) (g : Change),
      OnStrips (-B) (contractRows σ c P ∣[(k:ℤ)] g))
    (ht : (capacity Γ s m:ℝ) * (k+2*(capacity Γ s m:ℝ)) + 1 ≤
      12 * (((X:ℝ)-e)/(2*w) - (capacity Γ s m:ℝ) * B)) :
    LinearIndependent K (table X V).row := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have he := profile_bound (profile_contract hp σ c) (contract_lifts hl σ c)
    hb (hg c) (cut_decay hv hc) ht
  apply σ.injective
  rw [map_zero]
  apply Fintype.linearIndependent_iff.mp hi (σ ∘ c) _ i
  funext z
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact congrFun he z

theorem capacity_budget (Γ : Subgroup Change) (w r m : ℕ) (ha : 2*w*Γ.index ≤ A) :
    w*capacity Γ (r*(4*m)) (4*m) ≤ budget r A m := by
  simp only [capacity,Slots,Fintype.card_prod,Fintype.card_fin,budget]
  calc
    _ ≤ 2*w*Γ.index*(4*m+1)*(2*r*m+1) := by
      rw [show w * (Γ.index * ((r * (4 * m) + 1) * (4 * m + 1))) =
        w*Γ.index*(4*m+1)*(r*(4*m)+1) by ring]
      rw [show 2*w*Γ.index*(4*m+1)*(2*r*m+1) =
        w*Γ.index*(4*m+1)*(2*(2*r*m+1)) by ring]
      exact Nat.mul_le_mul_left _ (by nlinarith)
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha)

end Wronskian
end MockCoefficients
