module

public import MockCoefficients.PoleAbundance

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

theorem residue_trans (h : Maass M r F G) (c : CuspData w d F G) (hq : 0 < q)
    (b : CuspData w e (project w q a F) (projectedShadow w q a G)) {n : ℕ} (hn : 0 < n) :
    Density.transcends (sequence w e r (project w q a F) (projectedShadow w q a G)) n ↔
      Density.along q a (Density.transcends (sequence w d r F G)) n := by
  unfold Density.along Density.transcends sequence
  rw [Nat.sub_add_cancel hn,project_coefficient h.toWithShadow c hq b hn]
  by_cases he : n ≡ a [MOD q]
  · rw [ite_eq_left he,and_iff_right he]
  rw [ite_eq_right he]
  exact iff_of_false (fun ht => ht isAlgebraic_zero) (fun ha => he ha.1)

theorem polar_progression (h : Maass M r F G) (c : CuspData w d F G)
    (hq : 0 < q) (hp : ¬ Polar algs (-(r:ℤ)) (restrictH (project w q a F))) :
    Density.Abundant (Density.along q a (Density.transcends (sequence w d r F G))) := by
  obtain ⟨e,b⟩ := residue_data h c hq a
  exact (original_abundance (h.projected hq w a) b hp).mono
    (fun _ hn => (residue_trans h c hq b hn).mp)

theorem algebraic_residue_iff (h : Maass M r F G) (c : CuspData w d F G) (hq : 0 < q)
    (b : CuspData w e (project w q a F) (projectedShadow w q a G)) :
    (∀ i, sequence w e r (project w q a F) (projectedShadow w q a G) i ∈ algs) ↔
      ∀ n : ℕ, 0 < n → n ≡ a [MOD q] → positivePart w d r F G n ∈ algs := by
  constructor
  · intro ht n hn ha
    have he := ht (n-1)
    rwa [sequence,Nat.sub_add_cancel hn,project_coefficient h.toWithShadow c hq b hn,
      ite_eq_left ha] at he
  intro ht i
  rw [sequence,project_coefficient h.toWithShadow c hq b (Nat.succ_pos i)]
  split
  · exact ht _ (Nat.succ_pos i) ‹_›
  exact zero_mem _

end Arithmetic
end MockCoefficients
