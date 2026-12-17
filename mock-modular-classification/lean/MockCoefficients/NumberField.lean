module

public import MockCoefficients.ResidueCoefficients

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

theorem lattice_field {L : Submodule ℤ ℂ} (hL : L.FG) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ ∀ x ∈ L, x ∈ algs → x ∈ K := by
  let A := algs.toSubalgebra.toSubring.toAddSubgroup.toIntSubmodule
  have hs : (L ⊓ A).FG := hL.of_le inf_le_left
  obtain ⟨s,he⟩ := hs
  let K := IntermediateField.adjoin ℚ (s:Set ℂ)
  have ha (x) (hx : x ∈ (s:Set ℂ)) : x ∈ algs := by
    have hy := Submodule.subset_span (R := ℤ) hx
    rw [he] at hy
    exact hy.2
  refine ⟨K,IntermediateField.finiteDimensional_adjoin
    (fun x hx => (mem_algebraicClosure_iff.mp (ha x hx)).isIntegral),?_⟩
  have hsub : L ⊓ A ≤ K.toSubalgebra.toSubring.toAddSubgroup.toIntSubmodule := by
    rw [← he]
    exact Submodule.span_le.mpr (fun _ hx => IntermediateField.subset_adjoin ℚ _ hx)
  exact fun _ hx hy => hsub ⟨hx,hy⟩

theorem bol_weak (h : Maass M r F G) [NeZero M] :
    Weak M ((r+2:ℕ):ℤ) (restrictH (bol r F)) := by
  refine ⟨h.bol_invariant,restrict_holo (fun _ hu => h.toWithShadow.bol_holo hu),fun γ => ?_⟩
  obtain ⟨_,hd,_⟩ := (h.weak γ).2
  exact expands_of_clear hd

theorem principal_coeff (h : Maass M r F G) (c : CuspData w d F G)
    (hp : Polar algs (-(r:ℤ)) (restrictH F)) (n : ℕ) (hn : n < d) :
    coeff w d r F G n ∈ algs := by
  have hg := hp 1
  rw [SlashAction.slash_one] at hg
  have hx := c.expansion h.toWithShadow
  have he : Expansion (↑(w:ℚ)) d (restrictH (plus w r F G)) := by simpa using hx
  have hb : IsBoundedAtImInfty (restrictH F - restrictH (plus w r F G)) := by
    change IsBoundedAtImInfty (restrictH (F - (F - _)))
    rw [sub_sub_cancel]
    exact Filter.ZeroAtFilter.boundedAtFilter (c.tail h.toWithShadow).zero
  simpa [Jet.coeff] using (over_with_remainder he hb).mp hg n hn

def multiplied (w d r : ℕ) (F G : ℂ → ℂ) (n : ℕ) :=
  (((n:ℂ)-d)/w)^(r+1) * coeff w d r F G n

theorem multiplied_algebraic (h : Maass M r F G) (c : CuspData w d F G)
    (ha : ∀ n : ℕ, 0 < n → positivePart w d r F G n ∈ algs) (n : ℕ) :
    multiplied w d r F G n ∈ algs := by
  by_cases he : n = d
  · simp [multiplied,he]
  apply algs.mul_mem (pow_mem
    (algs.div_mem (algs.sub_mem (natCast_mem _ _) (natCast_mem _ _)) (natCast_mem _ _)) _)
  rcases lt_or_gt_of_ne he with hn|hn
  · exact principal_coeff h c (period_descent h c le_rfl ha) n hn
  · simpa [positivePart,Nat.sub_add_cancel hn.le] using ha (n-d) (Nat.sub_pos_of_lt hn)

theorem jet_lattice (h : Maass M r F G) (c : CuspData w d F G) :
    ∃ L : Submodule ℤ ℂ, L.FG ∧ ∀ n, multiplied w d r F G n ∈ L := by
  have hw : 0 < w := by exact_mod_cast c.width
  let : NeZero w := ⟨hw.ne'⟩
  let : NeZero (w*M) := ⟨(mul_pos hw h.level).ne'⟩
  obtain ⟨L,hL,hb⟩ := (bol_weak (raise_level h hw)).small
  have hs := c.bol_series h.toWithShadow
  refine ⟨L,hL,fun n => ?_⟩
  have he := hb ((M:ℤ) * ((n:ℤ)-d))
  have hx := expand_width h.level hs.expansion ((n:ℤ)-d)
  rw [← entry_rows hs.expansion,hs.coeff] at hx
  change rows (w*M) (restrictH (bol r F)) _ ∈ L at he
  rw [hx] at he
  simpa only [Complex.ofReal_natCast,multiplied] using he

theorem coefficient_number_field (h : Maass M r F G) (c : CuspData w d F G)
    (ha : ∀ n : ℕ, 0 < n → positivePart w d r F G n ∈ algs) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧
      (∀ n, multiplied w d r F G n ∈ K) ∧ ∀ n, n ≠ d → coeff w d r F G n ∈ K := by
  obtain ⟨L,hL,hb⟩ := jet_lattice h c
  obtain ⟨K,hK,hc⟩ := lattice_field hL
  have he (n) := hc _ (hb n) (multiplied_algebraic h c ha n)
  refine ⟨K,hK,he,fun n hn => ?_⟩
  have hw : (w:ℂ) ≠ 0 := by exact_mod_cast (show 0 < w by exact_mod_cast c.width).ne'
  have hx : (n:ℂ)-d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
  have ht := K.div_mem (he n) (pow_mem
    (K.div_mem (K.sub_mem (natCast_mem K n) (natCast_mem K d)) (natCast_mem K w)) (r+1))
  rwa [multiplied,mul_div_cancel_left₀ _ (pow_ne_zero _ (div_ne_zero hx hw))] at ht

end Arithmetic
end MockCoefficients
