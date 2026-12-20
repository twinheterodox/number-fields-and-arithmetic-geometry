module

public import OnoSums.Hecke

@[expose] public section
noncomputable section
namespace OnoSums

abbrev Two := ℂ × ℂ
abbrev EndTwo := Two →ₗ[ℂ] Two

/-- The projections of the individual translations to a primitive copy
at common level. The oldform projection reads the first coefficient on
the good eigenspace. Conjugation reverses each translation. -/
structure Pullback (t b t' b' : ℂ) (e : A) (s : ℕ) [NeZero s] extends TwistSystem s e where
  T : ZMod s → EndTwo
  S : EndTwo
  algV : ∀ j, (T j (0,1)).1 ∈ A ∧ (T j (0,1)).2 ∈ A
  conjugate : S (1,0) = imageU t' b'
  natural : ∀ j, T j (imageU t b) = S (T (-j) (1,0))
  projection : ∀ w : ZMod s → ℂ, invariant w →
    eigensystem good c (fun p => χ p * eigenval p) (fourierTwist w f) →
    ∑ j, w j • T j (1,0) = (fourierTwist w f 1,0)

namespace Pullback
variable {s : ℕ} [NeZero s] {t b t' b' : ℂ} {e : A} (D : Pullback t b t' b' e s)

def R : EndTwo := ∑ j, twistWeights D.χ j • D.T j

theorem transfer (v : Two) : D.R v = ∑ j, twistWeights D.χ j • D.T j v := by
  simp [R,LinearMap.sum_apply]

theorem holomorphic : D.R (1,0) = (1,0) := by
  rw [D.transfer,D.projection _ (translate_invariant D.quadratic) D.twisted,D.first]

theorem involution : D.R (imageU t b) = (e:ℂ) • imageU t' b' := by
  rw [D.transfer,← D.conjugate,← D.holomorphic,D.transfer,map_sum,Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.neg (ZMod s)) _ _ fun j => ?_
  change _ = (e:ℂ) • D.S (twistWeights D.χ (-j) • D.T (-j) (1,0))
  rw [D.natural,map_smul,smul_smul,← translate_parity D.evenOdd,neg_neg]

theorem algebraic : (D.R (0,1)).1 ∈ A ∧ (D.R (0,1)).2 ∈ A := by
  rw [D.transfer,Prod.fst_sum,Prod.snd_sum]
  exact ⟨A.sum_mem fun j _ => A.mul_mem (translate_algebraic D.alg j) (D.algV j).1,
         A.sum_mem fun j _ => A.mul_mem (translate_algebraic D.alg j) (D.algV j).2⟩

include D in
theorem map_exists : ∃ c d : A, twistMap c d (imageU t b) = (e:ℂ) • imageU t' b' := by
  let c : A := ⟨_,D.algebraic.1⟩
  let d : A := ⟨_,D.algebraic.2⟩
  have h : D.R (0,1) = ((c:ℂ),(d:ℂ)) := rfl
  have hm (v : Two) : D.R v = twistMap c d v := by
    have hv : v = v.1 • ((1,0):Two) + v.2 • ((0,1):Two) := by ext <;> simp
    conv_lhs => rw [hv,map_add,map_smul,map_smul,D.holomorphic,h]
    ext <;> simp [twistMap,mul_comm]
  exact ⟨c,d,(hm _).symm.trans D.involution⟩

end Pullback
end OnoSums
