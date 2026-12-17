module

public import MockCoefficients.LaurentRows
public import MockCoefficients.MaassShadow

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

variable {d r : ℕ} {F G : ℂ → ℂ}

theorem from_crop (hp : Period N f) (hd : MDiff f)
    (hb : IsBoundedAtImInfty (crop N d f)) : Expansion N d f :=
  ⟨level_pos N,crop_period hp d,crop_holo hd N d,hb⟩

theorem expands_of_clear (h : Expansion N d f) : Expands N f := by
  have ha : Expands N (crop N d f) :=
    (hasExpansion_qExpansion (N := N) h.per h.hol h.bdd).expands
  have he : crop N d f / (q N ^ d) = f := by
    funext u
    simp only [Pi.div_apply,Pi.pow_apply,crop,mul_div_cancel_left₀ _ (pow_ne_zero d (q_ne N u))]
  exact he ▸ ha.div ((q_series N).expands.pow d)

theorem entry_rows (h : Expansion N d f) (n : ℕ) :
    entry N d f n = rows N f ((n:ℤ)-d) := by
  have he := (hasExpansion_qExpansion (N := N) h.per h.hol h.bdd).unique
    (crop_series (expands_of_clear h) d)
  rw [entry,← coeff_coe_powerSeries,he,HahnSeries.coeff_single_mul,one_mul]
  rfl

theorem entry_one (h : Expansion 1 d f) (n : ℕ) :
    entry 1 d f (n+d) = rows 1 f n := by
  have h' : Expansion (↑(1:ℕ)) d f := by simpa using h
  simpa using entry_rows (N := 1) h' (n+d)

theorem essential_bol (h : Jet.Maass N r F G)
    (hi : ∀ γ ∈ Gamma1 N, restrictH F ∣[-(r:ℤ)] γ = restrictH F) :
    Essential N ((r+2:ℕ):ℤ) (restrictH (Jet.bol r F)) := by
  have hc (γ : SL(2, ℤ)) :
      ∃ d, Expansion N d (Jet.differentiated r F γ) ∧
        entry N d (Jet.differentiated r F γ) d = 0 := (h.weak γ).2
  refine ⟨⟨h.bol_invariant,Jet.restrict_holo (fun _ hu => h.toWithShadow.bol_holo hu),?_⟩,
    fun γ hγ => h.toWithShadow.bol_modular (hi γ hγ),?_⟩
  · intro γ
    obtain ⟨d,hd,_⟩ := hc γ
    exact expands_of_clear hd
  · intro γ
    obtain ⟨d,hd,he⟩ := hc γ
    rw [entry_rows hd,sub_self] at he
    exact he

theorem positive_rows (c : Jet.CuspData 1 d F G) (h : Jet.WithShadow r F G) (n : ℕ) :
    rows 1 (restrictH (Jet.bol r F)) (n+1) =
      ((n:ℂ)+1)^(r+1) * Jet.coeff 1 d r F G (n+1+d) := by
  have hs := c.bol_series h
  have he := (entry_one hs.expansion (n+1)).symm.trans (hs.coeff _)
  simpa using he

theorem algebraic_denominator (c : Jet.CuspData 1 d F G) (h : Jet.WithShadow r F G)
    (he : Essential N ((r+2:ℕ):ℤ) (restrictH (Jet.bol r F))) :
    ∃ D : ℕ, 0 < D ∧ ∀ n : ℕ, Jet.coeff 1 d r F G (n+1+d) ∈ algs →
      IsIntegral ℤ ((D:ℂ) * (((n:ℂ)+1)^(r+1) * Jet.coeff 1 d r F G (n+1+d))) := by
  obtain ⟨D,hD,hb⟩ := he.common_denominator
  refine ⟨D,hD,fun n hn => ?_⟩
  rw [← positive_rows c h]
  apply hb
  rw [positive_rows c h]
  exact algs.mul_mem (pow_mem (algs.add_mem (natCast_mem _ _) (one_mem _)) _) hn

end Arithmetic
end MockCoefficients
