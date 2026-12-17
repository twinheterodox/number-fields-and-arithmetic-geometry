module

public import MockCoefficients.NumberField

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


open Jet Coordinates Filter
variable {M r w d : ℕ} {F G : ℂ → ℂ}

def negativePrimitive (w d r : ℕ) (F G : ℂ → ℂ) (i : ℕ) :=
  if i ≤ d then (-(i:ℂ)/w)^r * coeff w d r F G (d-i) else 0

theorem negative_factor (i : ℕ) (hi : i ≤ d) :
    multiplied w d r F G (d-i) =
      (-(i:ℂ)/w) * negativePrimitive w d r F G i := by
  rw [negativePrimitive,ite_eq_left hi,multiplied,Nat.cast_sub hi,sub_right_comm,sub_self,
    zero_sub,pow_succ',mul_assoc]

theorem positive_factor (n : ℕ) :
    multiplied w d r F G (n+d) =
      ((n:ℂ)/w) * Denom.jet r w (positivePart w d r F G) n := by
  rw [multiplied,Nat.cast_add,add_sub_cancel_right,pow_succ',mul_assoc]
  rfl

theorem all_integral (h : Maass M r F G) (c : CuspData w d F G)
    (ha : ∀ n : ℕ, 0 < n → positivePart w d r F G n ∈ algs) :
    ∃ D : ℕ, 0 < D ∧ ∀ n, IsIntegral ℤ ((D:ℂ) * multiplied w d r F G n) := by
  have hw : 0 < w := by exact_mod_cast c.width
  let : NeZero w := ⟨hw.ne'⟩
  let : NeZero (w*M) := ⟨(mul_pos hw h.level).ne'⟩
  obtain ⟨D,hD,hb⟩ := (bol_weak (raise_level h hw)).small.algebraic
  have hs := c.bol_series h.toWithShadow
  refine ⟨D,hD,fun n => ?_⟩
  have hx := expand_width h.level hs.expansion ((n:ℤ)-d)
  rw [← entry_rows hs.expansion,hs.coeff,Complex.ofReal_natCast] at hx
  change rows (w*M) (restrictH (bol r F)) _ = multiplied w d r F G n at hx
  rw [← hx]
  apply hb
  exact (show rows (w*M) (restrictH (bol r F)) ((M:ℤ)*((n:ℤ)-d)) ∈ algs by
    rw [hx]; exact multiplied_algebraic h c ha n)

theorem clear_negative (h : Maass M r F G) (c : CuspData w d F G)
    (ha : ∀ n : ℕ, 0 < n → positivePart w d r F G n ∈ algs) :
    ∃ B : ℕ, 0 < B ∧ ∀ i : ℕ, 0 < i →
      IsIntegral ℤ ((B:ℂ) * negativePrimitive w d r F G i) := by
  obtain ⟨D,hD,hb⟩ := all_integral h c ha
  have hw : (w:ℂ) ≠ 0 := by exact_mod_cast (show 0 < w by exact_mod_cast c.width).ne'
  refine ⟨D * d.factorial,mul_pos hD (Nat.factorial_pos _),fun i hi => ?_⟩
  by_cases hle : i ≤ d
  · obtain ⟨m,hm⟩ := Nat.dvd_factorial hi hle
    have hx := hb (d-i)
    rw [negative_factor i hle] at hx
    have he := (show IsIntegral ℤ (-(↑(m*w):ℂ)) from (isIntegral_natCast _).neg).mul hx
    rw [hm]
    convert he using 1
    simp only [Nat.cast_mul]
    field_simp
  · simp [negativePrimitive,hle]
    exact isIntegral_zero

theorem denominator_transfer (h : Maass M r F G) (c : CuspData w d F G)
    (ha : ∀ n : ℕ, 0 < n → positivePart w d r F G n ∈ algs)
    {δ : ℝ} (hδ : 0 < δ)
    (hJ : ∀ᶠ X : ℕ in atTop, ∀ D, Denom.ClearsFull (negativePrimitive w d r F G)
      (Denom.jet r w (positivePart w d r F G)) X D → δ * X ≤ Real.log D) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      c * X ≤ Real.log (Denom.least (positivePart w d r F G) X) ∧
      Real.log (Denom.least (positivePart w d r F G) X) ≤ C * X := by
  obtain ⟨B,hB,hp⟩ := clear_negative h c ha
  obtain ⟨L,hL,hb⟩ := jet_bound h c
  exact Denom.growth (L := L) (by exact_mod_cast c.width) hB hp
    (fun _ => ⟨hL,fun n hn => hb n (ha n (Finset.mem_Icc.mp hn).1)⟩) hδ hJ

end Arithmetic
end MockCoefficients
