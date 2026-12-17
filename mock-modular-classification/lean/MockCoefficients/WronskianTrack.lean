module

public import MockCoefficients.WronskianGrading

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Arcs Jet Monodromy UpperHalfPlane
open OAI.NumberTheory.Transcendence.MumfordTate.CForms
open scoped Matrix MatrixGroups
variable {D : Change → ℂ} {r s m : ℕ}

theorem weighted_sum {ι : Type} (u : Finset ι) (f : ι → Change → ℂ)
    (h : ∀ i, Weighted r D s m (f i)) :
    Weighted r D s m (fun g => ∑ i ∈ u, f i g) := by
  induction u using Finset.induction with
  | empty =>
    simp only [sum_empty]
    exact Submodule.zero_mem _
  | @insert i u hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

theorem weighted_prod {ι : Type} (u : Finset ι) (f : ι → Change → ℂ)
    (h : ∀ i, Weighted r D 1 0 (f i)) :
    Weighted r D u.card 0 (fun g => ∏ i ∈ u, f i g) := by
  induction u using Finset.induction with
  | empty =>
    simp only [prod_empty,card_empty]
    exact unit_weight r D
  | @insert i u hi ih =>
    simp only [prod_insert hi,card_insert_of_notMem hi,Nat.add_comm (card u)]
    exact (h i).mul ih

theorem coordinate_weight (r : ℕ) (D : Change → ℂ) (i : Fin 2) :
    Weighted r D 1 0 (fun g => (g 1 i:ℂ)) := by
  fin_cases i
  · exact Submodule.subset_span ⟨1,0,0,by simp,le_rfl,by funext g; simp [mono]⟩
  · exact Submodule.subset_span ⟨0,1,0,by simp,le_rfl,by funext g; simp [mono]⟩

theorem denominator_weight (r : ℕ) (D : Change → ℂ) (z : ℍ) :
    Weighted r D 1 0 (fun g => den g z) := by
  simpa only [den,lin,mul_comm] using
    ((coordinate_weight r D 0).scale z).add (coordinate_weight r D 1)

theorem track_weight (D : Change → ℂ) (x : TensorIndex r → ℂ) :
    Weighted r D r 1 (fun g => D g + Monodromy.shift x (bottom g)) := by
  have hd : Weighted r D r 1 D :=
    Submodule.subset_span ⟨0,0,1,by simp,le_rfl,by funext g; simp [mono]⟩
  apply hd.add
  apply Weighted.raise (m := 0) _ (Nat.zero_le _)
  apply weighted_sum (f := fun b g => Eichler.tensor (vec (bottom g)) b * x b)
  intro b
  have he (i : Fin r) : Weighted r D 1 0 (fun g => vec (bottom g) (b i)) := by
    generalize b i = k
    fin_cases k
    · exact coordinate_weight r D 0
    · exact coordinate_weight r D 1
  have hh := (weighted_prod univ (fun i g => vec (bottom g) (b i)) he).scale (x b)
  simpa only [Eichler.tensor,card_univ,Fintype.card_fin,mul_comm] using hh

end Wronskian
end MockCoefficients
