module

public import OnoSums.Orbits

@[expose] public section
noncomputable section
namespace OnoSums

open IntermediateField Polynomial

theorem moved_injective : Function.Injective moved := by
  intro n m h
  have h0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have e := mul_right_cancel₀ h0 h
  have eq : Real.exp ((n:ℝ) * 2) = Real.exp ((m:ℝ) * 2) := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_natCast,
      Complex.ofReal_ofNat] using e
  exact_mod_cast mul_right_cancel₀ (by norm_num : (2:ℝ) ≠ 0) (Real.exp_injective eq)

/-- Lemma 3. No single finite set of levels is fixed in advance. -/
theorem central {ι : Type} (B : Systems ι) (ho : orbit B) :
    Transcendental (⨆ i, svField B i : IntermediateField A ℂ) (Real.pi : ℂ) := by
  classical
  refine transcendental_iff.mpr fun f hf => ?_
  obtain ⟨s,hs⟩ := finite_support (svField B) f
  by_contra hn
  let K : IntermediateField A ℂ := ⨆ i, svField B i
  have ne : f.map (algebraMap K ℂ) ≠ 0 := Polynomial.map_ne_zero hn
  apply ne
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine (Set.infinite_range_of_injective moved_injective).mono ?_
  rintro _ ⟨n,rfl⟩
  obtain ⟨R,hr,ht,hle⟩ := fixed_field ho s n
  change (f.map (algebraMap K ℂ)).eval (moved n) = 0
  rw [Polynomial.eval_map]
  exact transfer_poly f (fun j => hle (hs j)) ht hr hf

theorem central_subfield {ι : Type} (B : Systems ι) (ho : orbit B)
    (F : ι → IntermediateField A ℂ) (he : ∀ i, F i ≤ svField B i) :
    Transcendental (⨆ i, F i : IntermediateField A ℂ) (Real.pi : ℂ) := by
  let K : IntermediateField A ℂ := ⨆ i, F i
  let L : IntermediateField A ℂ := ⨆ i, svField B i
  have hle : K ≤ L := iSup_mono he
  let : Algebra K L := (inclusion hle).toAlgebra
  have : IsScalarTower K L ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact fun h => central B ho (IsAlgebraic.tower_top L h)

end OnoSums
