module

public import MockCoefficients.Level

@[expose] public section
noncomputable section
namespace MockCoefficients
open Function


namespace Coordinates
open Complex Arcs
open UpperHalfPlane hiding I
open scoped Matrix MatrixGroups Modular ModularForm Classical

open CongruenceSubgroup

theorem write_diagonal {N : ℕ} {x : ℤ} (hx : (x:ZMod N) = 1) :
    ∃ a : ℤ, x = 1 + N * a := by
  have h : ((x-1:ℤ):ZMod N) = 0 := by simp [hx]
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  exact ⟨a,by rw [← ha]; ring⟩

/-- Translation by t/q preserves modularity at a common principal level,
independent of t. -/
theorem level_translation {M q : ℕ} (hq : 0 < q) (t : ℤ)
    {s : Change} (hs : s ∈ CongruenceSubgroup.Gamma (M*q^2)) :
    ∃ g ∈ CongruenceSubgroup.Gamma M, Intertwines 1 ((t:ℚ)/q) s g := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Gamma_mem.mp hs
  obtain ⟨a,ha⟩ := write_diagonal h₁
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₂
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₃
  obtain ⟨d,hd⟩ := write_diagonal h₄
  push_cast at ha hb hc hd
  have he := s.det_coe
  rw [Matrix.det_fin_two,ha,hb,hc,hd] at he
  let g : Change := ⟨!![s 0 0 + M*q*t*c, s 0 1 + M*q*t*(d-a) - M*t^2*c;
    s 1 0, s 1 1 - M*q*t*c],by
      simp [Matrix.det_fin_two,ha,hb,hc,hd]
      linear_combination he⟩
  refine ⟨g,?_,?_⟩
  · rw [Gamma_mem]
    simp [g,ha,hb,hc,hd]
  have hq' : (q:ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  simp [Intertwines,g,ha,hb,hc,hd]
  repeat' apply And.intro
  all_goals first | solve | field_simp | (field_simp; ring)

theorem invariant_translation {M q : ℕ} (hq : 0 < q) (t : ℤ) {F : ℍ → ℂ} {k : ℤ}
    (h : ∀ g ∈ CongruenceSubgroup.Gamma M, F ∣[k] g = F) :
    ∀ s ∈ CongruenceSubgroup.Gamma (M*q^2),
      (F ∘ move one_pos ((t:ℚ)/q)) ∣[k] s = F ∘ move one_pos ((t:ℚ)/q) := by
  intro s hs
  obtain ⟨g,hg,he⟩ := level_translation hq t hs
  rw [he.slash,h g hg]

end Coordinates

end MockCoefficients
