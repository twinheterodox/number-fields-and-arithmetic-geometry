module

public import MockCoefficients.WronskianStrip

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Arcs Jet UpperHalfPlane
open scoped Matrix MatrixGroups Modular ModularForm
variable {k : ℕ} {F : ℍ → ℂ}

theorem truncation_bound {J : Type} [Fintype J] {Γ : Subgroup Change} [Γ.FiniteIndex]
    (hF : F ≠ 0) (b : J → ℍ → ℂ)
    (h : ∀ g ∈ Γ, F ∣[(k:ℤ)] g ∈ Submodule.span ℂ (Set.range b))
    (lift : Change → ℂ → ℂ) (ha : ∀ g, AnalyticOnNhd ℂ (lift g) upper)
    (he : ∀ g, restrictH (lift g) = F ∣[(k:ℤ)] g)
    {B D : ℝ} (hb : 0 ≤ B)
    (hg : ∀ g j, Decay vertical (-B) (restrictH (iteratedDeriv j (lift g))))
    (hd : ∀ j, Decay vertical D (restrictH (iteratedDeriv j (lift 1)))) :
    let N := Γ.index * Fintype.card J
    12 * (D - N * B) < (N:ℝ) * (k+2*N) + 1 := by
  intro N
  obtain ⟨n,u,hn,⟨t,ht⟩,hne,hi⟩ := power_from_orbit hF b h lift ha he
  let a (i : Fin n) := (if i = t then D else 0) - B
  have hd' (i j : Fin n) : Decay vertical (a i)
      (restrictH (iteratedDeriv j.val ((lift ∘ u) i))) := by
    by_cases hti : i = t
    · subst i
      simp only [a,ite_true,Function.comp_apply,ht]
      exact (hd _).weaken (sub_le_self _ hb)
    · simp only [a,hti,ite_false,zero_sub,Function.comp_apply]
      exact hg _ _
  have hsum : ∑ i, a i = D - n * B := by
    simp [a,sum_sub_distrib]
  have hw := decay_determinant a hd'
  rw [hsum] at hw
  have hv := valence (degree n k) (determinant_holo (fun i => ha (u i))) hne hi
  by_contra! hc
  apply hv
  apply vertical_bound _ hi hw
  have h₁ : (degree n k:ℝ) ≤ (N:ℝ) * (k+2*N) := by
    exact_mod_cast (degree_bound n k).trans (Nat.mul_le_mul hn
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hn) k))
  have h₂ : (n:ℝ) ≤ N := by exact_mod_cast hn
  linarith [mul_le_mul_of_nonneg_right h₂ hb]

end Wronskian
end MockCoefficients
