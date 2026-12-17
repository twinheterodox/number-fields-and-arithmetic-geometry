module

public import MockCoefficients.ActiveForms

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
variable {r d : ℕ} {ι J : Type} [Fintype ι] [Fintype J] (D : PlaneData ι N r)
  {F G : ℂ → ℂ}

/-- The slope relation for one representative of each non-CM class.
The label is absent for algebraic lines. -/
def PlaneData.Affine (L : ι → Option J) (x : J → ℂ) :=
  ∃ A C : ι → ℂ, (∀ i, A i ∈ algs ∧ C i ∈ algs ∧ C i ≠ 0) ∧
    ∀ i, D.β i = A i + C i * (L i).elim 0 x

theorem PlaneData.grouped_expansion (hm : Maass N r F G)
    (hi : ∀ γ ∈ Gamma1 N, restrictH F ∣[-(r:ℤ)] γ = restrictH F)
    (c : CuspData 1 d F G) (g : CuspSpace N r) (hg : restrictH G = (g : ℍ → ℂ))
    {L : ι → Option J} {x : J → ℂ} (hx : D.Affine L x) :
    ∃ (b : ℕ → ℂ) (B : D.Used g L → CuspSpace N r),
      (∀ j i, D.u.repr (B j) i ≠ 0 ↔ L i = some j.val ∧ D.inShadow g i) ∧
      LinearIndependent ℂ (fun j => cuspRows N r (B j)) ∧
      MockCoefficients.expansion (polarField (-(r:ℤ)) (restrictH F)) (sequence 1 d r F G)
        b (MockCoefficients.weight r) (fun n j => cuspRows N r (B j) n) (fun j : D.Used g L => x j.val) := by
  obtain ⟨a,μ,l,hl,hs,he⟩ := D.raw_expansion hm hi c g hg
  obtain ⟨A,C,hC,hβ⟩ := hx
  let X (j : D.Used g L) := x j.val
  let Y (i) := A i + C i * (D.labelFor g L i).elim 0 X
  let U (i) := cuspRows N r (D.u i)
  have ht (i) : l i * Y i = l i * D.β i := by
    by_cases h : l i = 0
    · rw [h,zero_mul,zero_mul]
    unfold Y X
    rw [D.slope_restrict g L x ((hs i).mpr h),hβ]
  have hw (n) : MockCoefficients.weight r n * sequence 1 d r F G n =
      a n + ∑ i, (l i * Y i - μ i) * U i n := by
    rw [he.2.2.2.2 n]
    refine congrArg (a n + ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [ht,mul_comm]
  have hz (i) (h : D.inShadow g i) : (l*C) i ≠ 0 :=
    mul_ne_zero ((hs i).mp h) (hC i).2.2
  refine ⟨offset a U μ l A,D.groupForm g L (l*C),D.group_support g L _ hz,
    D.group_independent g L _ hz,?_⟩
  simp_rw [D.group_rows]
  exact grouped (fun i n => he.2.2.2.1 n i) he.1
    (fun i => ⟨(hl i).1,(hl i).2,le_polar _ _ (hC i).1,le_polar _ _ (hC i).2.1⟩)
    (L := D.labelFor g L) (t := X) (fun _ => rfl) hw

end Arithmetic
end MockCoefficients
