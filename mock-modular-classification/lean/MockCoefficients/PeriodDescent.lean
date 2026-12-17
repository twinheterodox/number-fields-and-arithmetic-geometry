module

public import MockCoefficients.DilatedSeries
public import MockCoefficients.Denominators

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
variable {M r w d : ℕ} {F G : ℂ → ℂ} {K : IntermediateField ℚ ℂ}

theorem raise_level (h : Maass M r F G) (hw : 0 < w) : Maass (w*M) r F G := by
  refine ⟨h.toWithShadow,mul_pos hw h.level,?_,h.growth,h.vanishes⟩
  intro g hg
  apply h.invariant
  rw [Gamma_mem] at hg ⊢
  obtain ⟨a,b,c,e⟩ := hg
  let φ := ZMod.castHom (dvd_mul_left M w) (ZMod M)
  exact ⟨by simpa using congrArg φ a,by simpa using congrArg φ b,
    by simpa using congrArg φ c,by simpa using congrArg φ e⟩

theorem at_infinity (h : Maass M r F G) (hw : 0 < w)
    (hp : ∀ u ∈ upper, F (u+w) = F u) : ∃ d, CuspData w d F G := by
  have hg := h.growth 1
  have hz := h.vanishes 1
  simp only [SlashAction.slash_one] at hg hz
  obtain ⟨d,hd⟩ := clear_polar hw hg
  exact ⟨d,by exact_mod_cast hw,hp,hd,hz⟩

def positivePart (w d r : ℕ) (F G : ℂ → ℂ) (n : ℕ) := coeff w d r F G (n+d)

theorem period_descent (h : Maass M r F G) (c : CuspData w d F G) (hK : algs ≤ K)
    (ha : ∀ n : ℕ, 0 < n → positivePart w d r F G n ∈ K) :
    Polar K (-(r:ℤ)) (restrictH F) := by
  have hw : 0 < w := by exact_mod_cast c.width
  have h' := raise_level h hw
  have H := dilate_maass h'
  let : NeZero ((w*M)^2) := ⟨H.level.ne'⟩
  apply (Coordinates.polar_iff hK (a := (↑(w*M):ℚ)) (by exact_mod_cast h'.level) 0).mp
  rw [← dilate_move h'.level]
  apply (H.polar K).mp
  apply AllOver.polar
  apply (essential_bol H (dilate_invariant h')).descend_positive hK
  intro n
  rw [← Nat.cast_add_one,dilated_row h' c]
  split
  · rename_i hn
    exact K.mul_mem (pow_mem (natCast_mem _ _) _) (ha _ (Nat.div_pos (Nat.le_of_dvd
      (Nat.succ_pos n) hn) h.level))
  · exact zero_mem _

theorem polar_inclusion (h : Maass M r F G) (c : CuspData w d F G) :
    Polar (generated algs (fun n : ℕ => positivePart w d r F G (n+1)))
      (-(r:ℤ)) (restrictH F) := by
  refine period_descent h c le_sup_left (fun n hn => ?_)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  apply (show IntermediateField.adjoin ℚ (Set.range (fun n : ℕ =>
    positivePart w d r F G (n+1))) ≤ generated algs (fun n : ℕ =>
      positivePart w d r F G (n+1)) from le_sup_right)
  exact IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self m)

theorem jet_bound (h : Maass M r F G) (c : CuspData w d F G) :
    ∃ L : ℕ, 0 < L ∧ ∀ n, positivePart w d r F G n ∈ algs →
      IsIntegral ℤ ((L:ℂ) * Denom.jet (r+1) w (positivePart w d r F G) n) := by
  have hw : 0 < w := by exact_mod_cast c.width
  have h' := raise_level h hw
  have H := dilate_maass h'
  let : NeZero ((w*M)^2) := ⟨H.level.ne'⟩
  obtain ⟨D,hD,hb⟩ := (essential_bol H (dilate_invariant h')).common_denominator
  refine ⟨D*(w*M)^(r+1),mul_pos hD (pow_pos h'.level _),fun n hn => ?_⟩
  have he := dilated_row h' c (M*n)
  rw [ite_eq_left (dvd_mul_right _ _),Nat.mul_div_cancel_left _ h.level] at he
  have hi := hb (↑(M*n)) (by rw [he]; exact algs.mul_mem (pow_mem (natCast_mem _ _) _) hn)
  rw [he] at hi
  convert hi using 1
  simp only [Denom.jet,positivePart,Nat.cast_mul,Nat.cast_pow,mul_assoc]
  have hnw : (w:ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  rw [← mul_assoc _ _ (coeff ..),← mul_pow]
  field_simp


theorem log_bound (h : Maass M r F G) (c : CuspData w d F G)
    (ha : ∀ n : ℕ, 0 < n → positivePart w d r F G n ∈ algs) :
    ∃ L : ℕ, 0 < L ∧ ∀ X, Real.log (Denom.least (positivePart w d r F G) X) ≤
      Real.log L + (↑(r+1):ℝ) * ((Real.log 4 + 4) * X) := by
  obtain ⟨L,hL,hb⟩ := jet_bound h c
  have hw : 0 < w := by exact_mod_cast c.width
  exact ⟨L,hL,fun _ => Denom.log_upper (r := r+1) hw
    ⟨hL,fun n hn => hb n (ha n (Finset.mem_Icc.mp hn).1)⟩⟩

end Arithmetic
end MockCoefficients
