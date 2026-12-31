module

public import Integrands.Area
public import Integrands.Ramanujan

@[expose] public section
noncomputable section
namespace Integrands
open MeasureTheory Real Set Submodule

theorem area_powers (C : Calculus)
    (prod : ∀ d e z w, z ∈ S d → w ∈ S e → z*w ∈ S (d+e))
    (q : ℕ) (hq : 1 ≤ q) (data : ellipticData q) :
    minimum S (area^q) q ∧ minimum R (area^q) (q+1) := by
  exact exact_counts C (powers_mem prod q hq) (excludes data)

theorem independent_volumes (q : ℕ) (hq : 2 ≤ q) (extra : Set ℂ) (D : Presentations q)
    (cp : copies q) (slice : volumes q ⊆ S q)
    (fam : ∀ m, 0 < m → Nonempty (System D ((R q : Set ℂ) ∪ extra) m)) :
    ∃ f : ℕ → ℂ, (∀ i, f i ∈ volumes q ∧ f i ∈ S q) ∧
      AlgebraicIndependent (FieldOf ((R q : Set ℂ) ∪ extra)) f := by
  exact extend_family hq cp slice fam

theorem critical_values (C : Calculus) (extra : Set ℂ) (x : Plane)
    (hx : x ≠ 0) (entries : ∀ i, x i ∈ S 11) (hb : brown x)
    (data : columnData x ((R 11 : Set ℂ) ∪ extra)) :
    AlgebraicIndependent (FieldOf ((R 11 : Set ℂ) ∪ extra)) ![critical 10,(π:ℂ) * critical 9] ∧
    ∀ j : Index, Transcendental (FieldOf ((R 11 : Set ℂ) ∪ extra)) (scaled j) ∧
      minimum S (scaled j) 11 ∧ minimum R (scaled j) 12 := by
  have h := column_independent hx data
  exact ⟨pair_independent h hb,each_value h hb C subset_union_left entries⟩

theorem one_volume (q m : ℕ) (hq : 2 ≤ q) (hm : 0 < m) (extra : Set ℂ) (D : Presentations q)
    (cp : copies q) (slice : volumes q ⊆ S q) (T : System D ((R q : Set ℂ) ∪ extra) m) :
    ∃ z ∈ volumes q, z ∈ S q ∧ ∀ c, cost D c < m → ∀ u ⊆ D.uses c,
      Transcendental (FieldOf (((R q : Set ℂ) ∪ extra) ∪ u)) z := by
  obtain ⟨z,hz,h⟩ := one_choice hq hm cp T
  exact ⟨z,hz,slice hz,fun c hc u hu => (h c hc u hu).2⟩

end Integrands
