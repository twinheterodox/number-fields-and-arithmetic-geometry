module

public import MockCoefficients.FamilyModel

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

variable {m l : ℕ} {K : IntermediateField ℚ ℂ}

def AllOver (K : IntermediateField ℚ ℂ) (N l : ℕ) (f : ℍ → ℂ) : Prop :=
  ∀ g : Change, ∃ d, Expansion N d (f ∣[(l:ℤ)] g) ∧
    entry N d (f ∣[(l:ℤ)] g) d = 0 ∧ ∀ n, entry N d (f ∣[(l:ℤ)] g) n ∈ K

omit [NeZero N] in
theorem Model.over (T : Model N l m f) (hK : algs ≤ K) : T.V.over K :=
  fun g n i => hK (T.local_alg g n i)

omit [NeZero N] in
theorem Model.all_over (T : Model N l m f) (b : Fin m → ℂ)
    (hb : ∀ g n, T.V.localCoeff b g n ∈ K) : AllOver K N l (restrictH (T.V.total b)) := by
  intro γ
  have he := (T.V.localEntry b γ⁻¹ 0).1
  have hc : T.V.localCoeff b γ⁻¹ (T.V.depth γ⁻¹) = 0 := by
    rw [Family.localCoeff,(T.V.localEntry _ _ _).2]
    simp [Density.row,T.local_zero]
  have ha := hb γ⁻¹
  simp only [Family.localCoeff,atCusp,inv_inv,T.width] at he hc ha
  exact ⟨_,he,hc,ha⟩

omit [NeZero N] in
theorem AllOver.polar (h : AllOver K N l f) : Coordinates.Polar K l f := by
  intro γ
  obtain ⟨d,hd,_,ha⟩ := h γ
  have he : Expansion (↑(N:ℚ)) d (f ∣[(l:ℤ)] γ) := by simpa using hd
  rw [Coordinates.over_expansion he]
  intro n _
  simpa using ha n

theorem Essential.descend_positive (hf : Essential N l f) (hK : algs ≤ K)
    (ha : ∀ n : ℕ, rows 1 f (n+1) ∈ K) : AllOver K N l f := by
  obtain ⟨m,⟨T⟩⟩ := hf.model
  rw [← T.eq]
  apply T.all_over
  refine T.V.positive_descent T.independent T.constant (T.over hK)
    (fun n i => hK (T.positive n i)) ?_
  intro n
  change entry 1 T.V.d (restrictH (T.V.total T.c)) (n+1+T.V.d) ∈ K
  rw [entry_one (T.V.atInfinity T.c n).1,T.eq]
  simpa using ha n

omit [NeZero N] in
theorem Model.local_polar (T : Model N l m f) (hp : Coordinates.Polar K l f) :
    ∀ g n, n < T.V.depth g → T.V.localCoeff T.c g n ∈ K := by
  rw [← T.eq] at hp
  exact (T.V.polar_local_iff (fun g => ⟨N,by simpa using T.width g⟩) T.c).mp hp

/-- The lift belongs to the same level and weight, has zero constants
and has every expansion in the given field. The remainder is a cusp form. -/
theorem Essential.split_polar (hf : Essential N l f) (hK : algs ≤ K)
    (hp : Coordinates.Polar K l f) :
    ∃ (b : ℍ → ℂ) (g : CuspForm (Gamma1 N) l),
      Modular.InvAt l (Gamma1 N) b ∧ MDiff b ∧ AllOver K N l b ∧ f = b + (g : ℍ → ℂ) := by
  obtain ⟨m,⟨T⟩⟩ := hf.model
  obtain ⟨a,g,_,ha,he⟩ := T.V.split_cusp (T.over hK) T.local_zero (T.local_polar hp)
  exact ⟨_,g,T.V.invariant a,(T.V.atInfinity a 0).1.holomorphic,T.all_over a ha,T.eq.symm.trans he⟩

variable {r d : ℕ} {F G : ℂ → ℂ}

theorem bol_descent (h : Jet.Maass N r F G)
    (hi : ∀ γ ∈ Gamma1 N, restrictH F ∣[-(r:ℤ)] γ = restrictH F)
    (c : Jet.CuspData 1 d F G) (hK : algs ≤ K)
    (ha : ∀ n : ℕ, Jet.coeff 1 d r F G (n+1+d) ∈ K) :
    Coordinates.Polar K (-(r:ℤ)) (restrictH F) := by
  apply (h.polar K).mp
  apply AllOver.polar
  apply (essential_bol h hi).descend_positive hK
  intro n
  rw [positive_rows c h.toWithShadow]
  exact K.mul_mem (pow_mem (K.add_mem (natCast_mem _ _) (one_mem _)) _) (ha n)

theorem polar_field (h : Jet.Maass N r F G)
    (hi : ∀ γ ∈ Gamma1 N, restrictH F ∣[-(r:ℤ)] γ = restrictH F)
    (c : Jet.CuspData 1 d F G) :
    Coordinates.Polar (generated algs (fun n : ℕ => Jet.coeff 1 d r F G (n+1+d)))
      (-(r:ℤ)) (restrictH F) := by
  refine bol_descent h hi c le_sup_left (fun n => ?_)
  apply (show IntermediateField.adjoin ℚ (Set.range (fun n : ℕ =>
    Jet.coeff 1 d r F G (n+1+d))) ≤ generated algs (fun n : ℕ =>
      Jet.coeff 1 d r F G (n+1+d)) from le_sup_right)
  exact IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self n)

end Arithmetic
end MockCoefficients
