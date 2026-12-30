module

public import Adelic.Regularity

@[expose] public section
noncomputable section
namespace Adelic
open Filter Submodule

variable {I : Type} [Finite I]

def reduceVec (k : Type) [Field k] (x : I → ℚ) : I → k := fun i => x i

theorem eventuallyDen (x : I → ℚ) :
    ∀ᶠ p : ℕ in atTop, ∀ (k : Type) [Field k] [CharP k p], ∀ i, ((x i).den : k) ≠ 0 := by
  have h : ∀ᶠ p : ℕ in atTop, ∀ i, (x i).den < p :=
    eventually_all.mpr fun _ => eventually_gt_atTop _
  filter_upwards [h] with p hp k _ _ i
  exact fun he => (hp i).not_ge (Nat.le_of_dvd (x i).den_pos
    ((CharP.cast_eq_zero_iff k p _).mp he))

/-- Transfer of spanning, with no choice of a preferred basis of conjugates.
The field and test subspace may both vary with the residue characteristic. -/
def spreads (s : Set (I → ℚ)) (p : ℕ) :=
  ∀ (k : Type) [Field k] [CharP k p] (W : Submodule k (I → k)),
    (∀ x ∈ s, reduceVec k x ∈ W) → W = ⊤

theorem spread {s : Set (I → ℚ)} (h : span ℚ s = ⊤) : ∀ᶠ p in atTop, spreads s p := by
  classical
  let P (x : I → ℚ) (p : ℕ) :=
    ∀ (k : Type) [Field k] [CharP k p] (W : Submodule k (I → k)),
      (∀ y ∈ s, reduceVec k y ∈ W) → reduceVec k x ∈ W
  have step : ∀ x ∈ span ℚ s, ∀ᶠ p in atTop, P x p := by
    intro x hx
    induction hx using span_induction with
    | mem x hx => exact Eventually.of_forall fun _ _ _ _ _ hW => hW _ hx
    | zero =>
      refine Eventually.of_forall fun p k _ _ W _ => ?_
      rw [show reduceVec k (0 : I → ℚ) = 0 by ext; simp [reduceVec]]; exact W.zero_mem
    | add x y _ _ ih jh =>
      filter_upwards [ih,jh,eventuallyDen x,eventuallyDen y] with p hp hq hx hy k _ _ W hw
      have he : reduceVec k (x+y) = reduceVec k x + reduceVec k y :=
        funext fun i => Rat.cast_add_of_ne_zero (hx k i) (hy k i)
      rw [he]
      exact W.add_mem (hp k W hw) (hq k W hw)
    | smul a x _ ih =>
      filter_upwards [ih,eventuallyDen x,eventually_gt_atTop a.den] with p hp hx ha k _ _ W hw
      have hn : (a.den : k) ≠ 0 := fun he =>
        ha.not_ge (Nat.le_of_dvd a.den_pos ((CharP.cast_eq_zero_iff k p _).mp he))
      have he : reduceVec k (a • x) = (a : k) • reduceVec k x :=
        funext fun i => Rat.cast_mul_of_ne_zero hn (hx k i)
      rw [he]
      exact W.smul_mem _ (hp k W hw)
  have hall : ∀ᶠ p in atTop, ∀ i, P (Pi.basisFun ℚ I i) p :=
    eventually_all.mpr fun i => step _ (by rw [h]; trivial)
  filter_upwards [hall] with p hp k _ _ W hw
  apply top_unique
  rw [← (Pi.basisFun k I).span_eq]
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  have he : reduceVec k (Pi.basisFun ℚ I i) = Pi.basisFun k I i := by
    ext j
    simp [Pi.basisFun_apply,reduceVec,Pi.single_apply,apply_ite]
  exact he ▸ hp i k W hw

/-- Rational adjoint coordinates at a complex base point. Density is
tested on closed stabilizers. Simplicity is in characteristic zero. -/
structure Betti (I : Type) where
  H : Type
  [group : Group H]
  adj : H →* ((I → ℚ) ≃ₗ[ℚ] (I → ℚ))
  loops : Subgroup H
  N : I → ℚ
  regular : N ≠ 0
  dense : ∀ W, loops ≤ stabilizes adj W → stabilizes adj W = ⊤
  simple : ∀ W, stabilizes adj W = ⊤ → W = ⊥ ∨ W = ⊤

namespace Betti
attribute [instance] group
variable (B : Betti I)

def orbit : Set (I → ℚ) := {x | ∃ g ∈ B.loops, B.adj g B.N = x}

omit [Finite I] in
theorem spans : span ℚ B.orbit = ⊤ := by
  let W := span ℚ B.orbit
  have stable (g : B.H) (hg : g ∈ B.loops) (x : I → ℚ) (hx : x ∈ W) : B.adj g x ∈ W := by
    induction hx using span_induction with
    | mem y hy =>
      obtain ⟨a,ha,rfl⟩ := hy
      exact subset_span ⟨g*a,B.loops.mul_mem hg ha,by rw [map_mul,mul_apply_eq_comp]⟩
    | zero => rw [map_zero]; exact W.zero_mem
    | add _ _ _ _ ih jh => rw [map_add]; exact W.add_mem ih jh
    | smul _ _ _ ih => rw [map_smul]; exact W.smul_mem _ ih
  have hs : B.loops ≤ stabilizes B.adj W := by
    intro g hg x
    refine ⟨stable g hg x,fun hx => ?_⟩
    have := stable _ (B.loops.inv_mem hg) _ hx
    simpa using this
  have hn : B.N ∈ W := subset_span ⟨1,B.loops.one_mem,by simp⟩
  exact (B.simple W (B.dense W hs)).resolve_left fun he => B.regular (by rwa [he,Submodule.mem_bot] at hn)

theorem large : ∀ᶠ p in atTop, spreads B.orbit p := spread B.spans

end Betti
end Adelic
