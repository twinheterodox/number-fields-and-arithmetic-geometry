module

public import MockCoefficients.PolarField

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
variable {K : IntermediateField ℚ ℂ} {l r d : ℕ} {F G : ℂ → ℂ}

theorem allOver_essential (hi : Modular.InvAt l (Gamma1 N) f)
    (hd : MDiff f) (ha : AllOver K N l f) : Essential N l f := by
  refine ⟨⟨fun γ hγ => hi γ (Modular.gamma_le_gamma1 _ hγ),hd,?_⟩,hi,?_⟩
  · intro γ
    obtain ⟨d,he,_⟩ := ha γ
    exact expands_of_clear he
  · intro γ
    obtain ⟨d,he,hz,_⟩ := ha γ
    rwa [entry_rows he,sub_self] at hz

theorem allOver_rows (hf : Essential N l f) (ha : AllOver K N l f)
    (n : ℕ) : rows 1 f n ∈ K := by
  obtain ⟨d,he,_,hb⟩ := ha 1
  rw [SlashAction.slash_one] at he hb
  have hh := hb (N*n+d)
  rw [entry_rows he,Nat.cast_add,add_sub_cancel_right,Nat.cast_mul] at hh
  rw [hf.one_row]
  exact hh

/-- The actual polar-field lift and cusp correction for the differentiated
form at a period-one level. Both summands have zero constant at every cusp. -/
theorem split_at_poles (h : Maass N r F G)
    (hi : ∀ γ ∈ Gamma1 N, restrictH F ∣[-(r:ℤ)] γ = restrictH F)
    (c : CuspData 1 d F G) :
    ∃ (b : ℍ → ℂ) (g : CuspForm (Gamma1 N) ((r+2:ℕ):ℤ)),
      Essential N ((r+2:ℕ):ℤ) b ∧
      AllOver (polarField (-(r:ℤ)) (restrictH F)) N (r+2) b ∧
      restrictH (bol r F) = b + (g : ℍ → ℂ) ∧
      ∀ n : ℕ, rows 1 b (n+1) ∈ polarField (-(r:ℤ)) (restrictH F) ∧
        ((n:ℂ)+1)^(r+1) * sequence 1 d r F G n =
          rows 1 b (n+1) + rows 1 (g : ℍ → ℂ) (n+1) := by
  have hf := essential_bol h hi
  obtain ⟨b,g,hi',hd,hb,he⟩ := hf.split_polar (le_polar _ _)
    ((h.polar _).mpr (polar_over_field h))
  have hh := allOver_essential hi' hd hb
  refine ⟨b,g,hh,hb,he,fun n => ⟨?_,?_⟩⟩
  · simpa using allOver_rows hh hb (n+1)
  · have hx : restrictH (bol r F) - b = (g : ℍ → ℂ) := by rw [he,add_sub_cancel_left]
    have hr := (hf.one.has.sub hh.one.has).eq
    rw [hx] at hr
    have hcoeff : rows 1 (g : ℍ → ℂ) (n+1) = rows 1 (restrictH (bol r F)) (n+1) -
        rows 1 b (n+1) := by rw [rows,hr,HahnSeries.coeff_sub]; rfl
    rw [hcoeff,add_sub_cancel,positive_rows c h.toWithShadow,sequence,positivePart,Nat.cast_one]

omit [NeZero N] in
theorem shadow_at_gamma1 (h : Maass N r F G)
    (hi : ∀ γ ∈ Gamma1 N, restrictH F ∣[-(r:ℤ)] γ = restrictH F) :
    ∃ g : CuspForm (Gamma1 N) ((r+2:ℕ):ℤ), (g : ℍ → ℂ) = restrictH G := by
  refine ⟨bundleCusp (Γ := Gamma1 N) (k := ((r+2:ℕ):ℤ))
    (fun γ hγ => h.toWithShadow.invariant_shadow (hi γ hγ)) (restrict_holo h.holo) h.vanishes,rfl⟩

end Arithmetic
end MockCoefficients
