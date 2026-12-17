module

public import MockCoefficients.MinorExpansion
public import Mathlib.RingTheory.Artinian.Module

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function Matrix Module
open scoped Classical

open PowerSeries Filter
variable {I K : Type} [Field K] [Fintype I]

def relations (A : I → PowerSeries K) (X : ℕ) : Submodule K (I → K) :=
  ⨅ n : ℕ, ⨅ _ : n ≤ X, LinearMap.ker
    ((coeff n).comp (Fintype.linearCombination K A))

theorem mem_relations {A : I → PowerSeries K} {X : ℕ} {c : I → K} :
    c ∈ relations A X ↔ ∀ n ≤ X, ∑ i, c i * coeff n (A i) = 0 := by
  simp [relations,Submodule.mem_iInf,LinearMap.mem_ker,Fintype.linearCombination_apply]

theorem anti_relations (A : I → PowerSeries K) : Antitone (relations A) := by
  intro m n hmn c hc
  exact mem_relations.mpr (fun j hj => mem_relations.mp hc j (hj.trans hmn))

theorem cut_independent {A : I → PowerSeries K} (h : LinearIndependent K A) :
    ∀ᶠ X : ℕ in atTop, LinearIndependent K (table X A).row := by
  let P : ℕ →o (Submodule K (I → K))ᵒᵈ :=
    ⟨fun n => OrderDual.toDual (relations A n),anti_relations A⟩
  obtain ⟨m,hm⟩ := IsArtinian.monotone_stabilizes P
  filter_upwards [eventually_ge_atTop m] with X hX
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have h0 : c ∈ relations A X := by
    apply mem_relations.mpr
    intro n hn
    have he := congrFun hc ⟨n,Nat.lt_succ_of_le hn⟩
    rw [Finset.sum_apply] at he
    exact he
  apply Fintype.linearIndependent_iff.mp h c
  apply PowerSeries.ext
  intro n
  have he : relations A X = relations A (max X n) :=
    (hm X hX).symm.trans (hm _ (hX.trans (le_max_left _ _)))
  rw [he] at h0
  simpa only [map_sum,map_smul,smul_eq_mul,map_zero] using
    mem_relations.mp h0 n (le_max_right _ _)

end Minors
end MockCoefficients
