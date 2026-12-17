module

public import MockCoefficients.Conjugate

@[expose] public section
noncomputable section
namespace MockCoefficients
open Function


namespace Coordinates
open Complex Arcs
open UpperHalfPlane hiding I
open scoped Matrix MatrixGroups Modular ModularForm Classical

open CongruenceSubgroup

/-- Conjugation by diag(M,1) on Γ₁(M²). -/
theorem level_dilation {M : ℕ} {s : Change} (hs : s ∈ Gamma1 (M^2)) :
    ∃ g ∈ CongruenceSubgroup.Gamma M, Intertwines M 0 s g := by
  obtain ⟨h₁,h₂,h₃⟩ := (Gamma1_mem _ _).mp hs
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₃
  rw [Nat.cast_pow] at hc
  have hd := s.det_coe
  rw [Matrix.det_fin_two,hc] at hd
  let g : Change := ⟨!![s 0 0, (M:ℤ) * s 0 1; (M:ℤ) * c, s 1 1], by
    simp [Matrix.det_fin_two]
    linear_combination hd⟩
  have hg : g ∈ CongruenceSubgroup.Gamma M := by
    rw [Gamma_mem]
    refine ⟨reduce_one h₁,?_,?_,reduce_one h₂⟩
    · change (((M:ℤ) * s 0 1 : ℤ) : ZMod M) = 0
      simp
    · change (((M:ℤ) * c : ℤ) : ZMod M) = 0
      simp
  refine ⟨g,hg,?_⟩
  simp [Intertwines,g,hc,mul_comm,mul_left_comm,pow_two]

theorem invariant_dilation {M : ℕ} (hM : 0 < M) {F : ℍ → ℂ} {k : ℤ}
    (h : ∀ g ∈ CongruenceSubgroup.Gamma M, F ∣[k] g = F) :
    ∀ s ∈ Gamma1 (M^2),
      (F ∘ move (a := M) (by exact_mod_cast hM) 0) ∣[k] s =
        F ∘ move (a := M) (by exact_mod_cast hM) 0 := by
  intro s hs
  obtain ⟨g,hg,he⟩ := level_dilation hs
  rw [he.slash,h g hg]

end Coordinates

end MockCoefficients
