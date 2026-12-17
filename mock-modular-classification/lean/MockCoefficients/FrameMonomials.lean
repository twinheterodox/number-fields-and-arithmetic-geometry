module

public import MockCoefficients.RowMonomials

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

open UpperHalfPlane
variable {ι : Type} [Fintype ι] {B : ℍ → Row} {H : ℂ → ℂ} {z : ℍ}

theorem IndependentAt.extract (h : IndependentAt Γ B H z)
    {c : ι → ℂ} {a b d : ι → ℕ}
    (hs : ∀ g ∈ Γ, ∑ i, c i * (B (g • z)).1 ^ a i * (B (g • z)).2 ^ b i *
      H (g • z : ℍ) ^ d i = 0) (j l m : ℕ) :
    ∑ i, (if l = a i then if m = b i then if j = d i then c i else 0 else 0 else 0) = 0 := by
  apply coeff_vanish (a := a) (b := b) (d := d)
  apply h _ (coord_bounded c a b d) (coord_regular c a b d)
  intro g hg
  simp only [coordSum,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  exact hs g hg

theorem IndependentAt.monomials (h : IndependentAt Γ B H z)
    {c : ι → ℂ} {a b d : ι → ℕ} (hi : Injective fun i => (a i,b i,d i))
    (hs : ∀ g ∈ Γ, ∑ i, c i * (B (g • z)).1 ^ a i * (B (g • z)).2 ^ b i *
      H (g • z : ℍ) ^ d i = 0) (i : ι) : c i = 0 := by
  have he := h.extract (a := a) (b := b) (d := d) hs (d i) (a i) (b i)
  rw [Finset.sum_eq_single i] at he
  · simpa using he
  · intro j _ hji
    by_cases ha : a i = a j
    · by_cases hb : b i = b j
      · have hd : d i ≠ d j := fun e => hji (hi (by simp [ha,hb,e])).symm
        simp [hd]
      simp [hb]
    simp [ha]
  · simp

end Monodromy
end MockCoefficients
