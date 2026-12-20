module

public import PeriodDimension.Region
public import PeriodDimension.Tate

@[expose] public section
noncomputable section
namespace PeriodDimension

open MeasureTheory Real MvPolynomial

abbrev RealAlg := algebraicClosure ℚ ℝ

/-- Membership depends on a finite list of weak polynomial sign tests. -/
def semi {d : ℕ} (K : Set (Point d)) : Prop :=
  ∃ S : Finset (MvPolynomial (Option (Fin d)) RealAlg),
    ∀ x y : Point d, (∀ q ∈ S, (aeval (coord x) q ≤ (0 : ℝ) ↔
      aeval (coord y) q ≤ (0 : ℝ))) → (x ∈ K ↔ y ∈ K)

/-- The subscript counts the coordinates before adjoining the vertical coordinate. -/
def volumes (d : ℕ) : Set ℂ :=
  {z | ∃ K : Set (Point d), semi K ∧ volume K ≠ ⊤ ∧ z = ((volume K).toReal : ℂ)}

def compactVolumes (d : ℕ) : Set ℂ :=
  {z | ∃ K : Set (Point d), semi K ∧ IsCompact K ∧ z = ((volume K).toReal : ℂ)}

def minimum (n : ℕ) (z : ℂ) : Prop :=
  z ∈ compactVolumes n ∧ ∀ d, d < n → z ∉ volumes d

/-- The positive effective periods, in their volume characterization. -/
def effective (z : ℂ) : Prop := ∃ d, z ∈ volumes d

def volumeField (d : ℕ) := IntermediateField.adjoin A (volumes d)

theorem compact_le (d : ℕ) : compactVolumes d ⊆ volumes d := by
  rintro z ⟨K,h,hK,rfl⟩
  exact ⟨K,h,hK.measure_lt_top.ne,rfl⟩

theorem basicClosed.semi {d : ℕ} {K : Set (Point d)} (h : basicClosed K) :
    PeriodDimension.semi K := by
  classical
  obtain ⟨S,hS⟩ := h
  let f := MvPolynomial.map (algebraMap ℤ RealAlg) (σ := Option (Fin d))
  have eval (x : Point d) (q : MvPolynomial (Option (Fin d)) ℤ) :
      aeval (coord x) (f q) = (aeval (coord x) q : ℝ) := by
    simp only [f,aeval_eq_eval₂Hom,eval₂Hom_map_hom,← IsScalarTower.algebraMap_eq]
  refine ⟨S.image f, ?_⟩
  intro x y he
  rw [hS,hS]
  exact forall_congr' fun q => forall_congr' fun hq => by
    simpa only [eval] using he (f q) (Finset.mem_image_of_mem f hq)

theorem pi_compact (n : ℕ) : (π:ℂ)^n ∈ compactVolumes n := by
  obtain ⟨hc,hk,hv⟩ := upper n
  refine ⟨solid n,hc.semi,hk,?_⟩
  rw [hv, ENNReal.toReal_ofReal (by positivity), Complex.ofReal_pow]

theorem pi_mem {d : ℕ} (pad : volumes 1 ⊆ volumes d) :
    (π:ℂ) ∈ volumeField d := by
  have hp := compact_le 1 (pi_compact 1)
  rw [pow_one] at hp
  exact IntermediateField.subset_adjoin A (volumes d) (pad hp)

end PeriodDimension
