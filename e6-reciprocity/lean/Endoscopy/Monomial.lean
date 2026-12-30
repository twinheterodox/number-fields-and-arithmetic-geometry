module

public import Endoscopy.Uniform

@[expose] public section
noncomputable section
namespace Endoscopy
open Finset

/-- Exponent tables in the two residue fields, in the order of the
nine-cycle. Root labels are additive on inertia. -/
def exponents (l h : ℕ) (i : Fin 9) : ℕ := h^i.val % l

def diagonal (l h : ℕ) : Prop :=
  (∑ i, exponents l h i) % l = 0 ∧
    ∀ i j, exponents l h i = exponents l h j ↔ i.val % 3 = j.val % 3

theorem diagonal19 : (∑ i, exponents 19 4 i) % 19 = 0 ∧
    Function.Injective (exponents 19 4) := by
  constructor
  · norm_num [exponents,Fin.sum_univ_succ]
  · unfold Function.Injective
    decide

theorem diagonalOther {l h : ℕ} (e : (l = 13 ∧ h = 3) ∨ (l = 691 ∧ h = 437)) :
    diagonal l h := by
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> constructor
  · norm_num [exponents,Fin.sum_univ_succ]
  · decide
  · norm_num [exponents,Fin.sum_univ_succ]
  · decide

structure Monomial (D : Level) (l : ℕ) where
  h : ℕ
  pair : (l = 13 ∧ h = 3) ∨ (l = 691 ∧ h = 437)
  q19 : D.q % 19 = 4
  other : D.q % l = h
  frob : ℕ → GQ
  target : Fin 19 → Fin l → Fin 9 → D.G
  power : GQ → Fin 19 × Fin l × Fin 9
  unram : ∀ p, ordinary D.q D.s p →
    D.target p = target (power (frob p)).1 (power (frob p)).2.1 (power (frob p)).2.2
  Root : Type
  small : Root → Prop
  large : Root → Prop
  disjoint : ∀ i, small i → ¬large i
  label : Root → ZMod 19 × ZMod l
  on19 : ∀ i, (label i).1 = 0 → small i
  onL : ∀ i, (label i).2 = 0 → large i

namespace Monomial
variable {D : Level} {l : ℕ} (f : Monomial D l)

def Ready : Prop :=
  (∑ i, exponents 19 (D.q % 19) i) % 19 = 0 ∧
    Function.Injective (exponents 19 (D.q % 19)) ∧ diagonal l (D.q % l) ∧
    ∀ r, f.label r ≠ (0,0)

theorem ready : f.Ready := by
  unfold Ready
  rw [f.q19,f.other]
  refine ⟨diagonal19.1,diagonal19.2,diagonalOther f.pair,fun r h => ?_⟩
  exact f.disjoint r (f.on19 r (by rw [h])) (f.onL r (by rw [h]))

end Monomial
end Endoscopy
