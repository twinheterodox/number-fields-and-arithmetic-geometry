module

public import MockCoefficients.AlgebraicDensity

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

open Jet Coordinates Projection Filter
variable {M q r w d e t a : ℕ} {F G : ℂ → ℂ}

/-- A transcendental polar term of the derivative at even one cusp forces
positive lower density in normalized coordinates. -/
theorem pole_abundance [NeZero M] (h : Maass M r F G)
    (hi : ∀ γ ∈ Gamma1 M, restrictH F ∣[-(r:ℤ)] γ = restrictH F)
    (c : CuspData 1 d F G) (hp : ¬ Polar algs (-(r:ℤ)) (restrictH F)) :
    Density.Abundant (Density.transcends (sequence 1 d r F G)) := by
  obtain ⟨m,⟨T⟩⟩ := (essential_bol h hi).model
  have hx : ¬ ∀ g n, n < T.V.depth g → T.V.localCoeff T.c g n ∈ algs := by
    intro hall
    apply hp
    apply (h.polar algs).mp
    rw [← T.eq]
    exact (T.V.polar_local_iff (fun g => ⟨M,by simpa using T.width g⟩) T.c).mpr hall
  push Not at hx
  obtain ⟨g,n,hn,ht⟩ := hx
  rw [Family.localCoeff,(T.V.localEntry T.c g n).2] at ht
  have hh : Transcendental ℚ (Density.row (T.V.localRow g n) T.c) := by
    exact fun ha => ht (mem_algebraicClosure_iff.mpr ha)
  refine T.V.abundant (w := MockCoefficients.weight r) hn (T.local_alg _ _)
    T.positive hh (fun i => pow_mem (algs.add_mem (natCast_mem _ _) (one_mem _)) _) ?_
  intro i
  rw [← (T.V.atInfinity T.c i).2]
  change entry 1 T.V.d (restrictH (T.V.total T.c)) (i+1+T.V.d) = _
  rw [entry_one (T.V.atInfinity T.c i).1,T.eq,Nat.cast_add,Nat.cast_one,positive_rows c h.toWithShadow]
  simp only [MockCoefficients.weight,sequence,positivePart,Nat.cast_one]

theorem original_abundance (h : Maass M r F G) (c : CuspData w d F G)
    (hp : ¬ Polar algs (-(r:ℤ)) (restrictH F)) :
    Density.Abundant (Density.transcends (sequence w d r F G)) := by
  have hw : 0 < w := by exact_mod_cast c.width
  have h' := raise_level h hw
  let := (⟨(pow_pos h'.level 2).ne'⟩ : NeZero ((w*M)^2))
  obtain ⟨e,hb⟩ := unit_data h'
  have hb' : CuspData 1 e (dilate (w*M) F) (newShadow (w*M) r G) := by simpa using hb
  have ht := pole_abundance (dilate_maass h') (dilate_invariant h') hb'
    (mt (Eigenforms.sparse_polar h').mp hp)
  refine ht.undilate h.level ?_
  intro n hn he
  unfold Density.transcends sequence at he
  rw [Nat.sub_add_cancel hn,sparse_coefficient h' c hb hn] at he
  split at he
  next hd =>
    have hm := Nat.div_pos (Nat.le_of_dvd hn hd) h.level
    refine ⟨_,hm,(Nat.mul_div_cancel' hd).symm,?_⟩
    rwa [Density.transcends,sequence,Nat.sub_add_cancel hm]
  exact (he isAlgebraic_zero).elim

end Arithmetic
end MockCoefficients
