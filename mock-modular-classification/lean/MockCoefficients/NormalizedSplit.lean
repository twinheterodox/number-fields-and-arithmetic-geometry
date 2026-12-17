module

public import MockCoefficients.ActualSplit

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Arithmetic

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open UpperHalfPlane ModularForm CongruenceSubgroup MatrixGroups LaurentSeries
open scoped Classical ModularForm Modular Manifold
open Arcs
variable {N : ℕ} [NeZero N] {k : ℤ} {f g : ℍ → ℂ}


open Jet Coordinates
variable {M r w d : ℕ} {F G : ℂ → ℂ}

theorem shadow_dilation_iff (hm : 0 < M) :
    restrictH (newShadow M r G) = 0 ↔ restrictH G = 0 := by
  constructor
  · intro hh
    funext z
    have ht : 0 < (M:ℝ) := by exact_mod_cast hm
    have hz : 0 < ((z:ℂ) / M).im := by simpa using div_pos z.im_pos ht
    have he := congrFun hh (⟨_,hz⟩ : ℍ)
    change (M:ℂ)^(r+1) * G ((M:ℂ)*((z:ℂ)/M)) = 0 at he
    have hn : (M:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [mul_div_cancel₀ _ hn] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hn)
  · intro hh
    funext z
    change (M:ℂ)^(r+1) * G ((M:ℂ)*z) = 0
    have hg : G ((M:ℂ)*z) = 0 := congrFun hh ⟨_,dilate_upper hm z.im_pos⟩
    rw [hg,mul_zero]

/-- Simultaneous normalization and decomposition at any sufficiently
divisible level. No field of definition is imposed on the input. -/
theorem normalized_split (h : Maass M r F G) (c : CuspData w d F G)
    (m : ℕ) (hm : 5 ≤ m) (hl : M ∣ m) (hw : w ∣ m) :
    let N := m^2
    let E := polarField (-(r:ℤ)) (restrictH F)
    let U := dilate m F
    let V := newShadow m r G
    ∃ (e : ℕ) (b : ℍ → ℂ) (g g' : CuspForm (Gamma1 N) ((r+2:ℕ):ℤ)),
      Maass N r U V ∧ CuspData 1 e U V ∧
      (g' : ℍ → ℂ) = restrictH V ∧
      (restrictH V = 0 ↔ restrictH G = 0) ∧
      (∀ K, generated K (sequence 1 e r U V) = generated K (sequence w d r F G)) ∧
      E ≤ generated algs (sequence w d r F G) ∧
      E = polarField ((r+2:ℕ):ℤ) (restrictH (bol r U)) ∧
      Essential N ((r+2:ℕ):ℤ) b ∧ AllOver E N (r+2) b ∧
      restrictH (bol r U) = b + (g : ℍ → ℂ) ∧
      ∀ n : ℕ, rows 1 b (n+1) ∈ E ∧ ((n:ℂ)+1)^(r+1) * sequence 1 e r U V n =
        rows 1 b (n+1) + rows 1 (g : ℍ → ℂ) (n+1) := by
  have hp : 0 < m := by omega
  have hh : Maass m r F G := by
    obtain ⟨j,hj⟩ := hl
    rw [hj,mul_comm]
    exact raise_level h (Nat.pos_of_mul_pos_left (hj ▸ hp))
  obtain ⟨e,he⟩ := unit_data hh
  have hu := dilate_maass hh
  have hi := dilate_invariant hh
  let : NeZero (m^2) := ⟨hu.level.ne'⟩
  have hc : CuspData 1 e (dilate m F) (newShadow m r G) := by simpa using he
  obtain ⟨g',hg'⟩ := shadow_at_gamma1 hu hi
  obtain ⟨b,g,hb,ha,hs,hn⟩ := split_at_poles hu hi hc
  rw [field_dilate hp] at ha hn
  refine ⟨e,b,g,g',hu,hc,hg',shadow_dilation_iff hp,?_,field_le_coefficients h c,?_,hb,ha,hs,hn⟩
  · obtain ⟨t,rfl⟩ := hw
    exact sparse_field hh c he
  · rw [field_bol hu,field_dilate hp]

end Arithmetic
end MockCoefficients
