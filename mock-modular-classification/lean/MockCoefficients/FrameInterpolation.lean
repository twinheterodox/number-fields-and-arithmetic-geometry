module

public import MockCoefficients.FrameZero

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Arcs Jet Wronskian Monodromy UpperHalfPlane CongruenceSubgroup
open scoped Matrix MatrixGroups Modular ModularForm
variable {N b k K : ℕ} {f : ℂ → ℂ} {I : Type} [Fintype I]

def values (N b : ℕ) (f : ℂ → ℂ) := entry (2*N) (pole N b) (restrictH f)

def jetsAt (N K b : ℕ) (f : ℂ → ℂ) (i : Fin (length N K b)) := values N b f i.val

theorem Scalar.series (h : Scalar (Gamma N) k b f) (hN : 0 < N) (z : ℍ) :
    HasSum (fun n => values N b f n * commonParam N z ^ n)
      (commonParam N z ^ pole N b * f z) :=
  (of_expansion (h.expansion hN)).sum _ z.im_pos

omit [Fintype I] in
theorem scalar_sum {a : I → ℂ → ℂ} (s : Finset I)
    (h : ∀ i, Scalar (Gamma N) k b (a i)) :
    Scalar (Gamma N) k b (fun z => ∑ i ∈ s, a i z) := by
  induction s using Finset.induction with
  | empty => simp only [sum_empty]; exact scalar_zero _ _ _
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

theorem interpolate (hN : 0 < N) (hk : k ≤ K)
    (hf : Scalar (Gamma N) k b f) {a : I → ℂ → ℂ}
    (ha : ∀ i, Scalar (Gamma N) k b (a i)) (c : I → ℂ)
    (hc : ∑ i, c i • jetsAt N K b (a i) = jetsAt N K b f) :
    ∑ i, c i • restrictH (a i) = restrictH f := by
  let g (z : ℂ) := (∑ i, c i * a i z) - f z
  let u (n : ℕ) := (∑ i, c i * values N b (a i) n) - values N b f n
  have hh : Scalar (Gamma N) k b g :=
    (scalar_sum (a := fun i z => c i * a i z) univ (fun i => (ha i).scale (c i))).sub hf
  have hz (n : ℕ) (hn : n < length N K b) : u n = 0 := by
    apply sub_eq_zero.mpr
    simpa only [jetsAt,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using
      congrFun hc (⟨n,hn⟩ : Fin (length N K b))
  have hs (z : ℍ) : HasSum (fun n => u n * commonParam N z ^ n)
      (commonParam N z ^ pole N b * g z) := by
    have he := (hasSum_sum (s := univ) (fun i _ => ((ha i).series hN z).mul_left
      (c i))).sub (hf.series hN z)
    simp only [mul_left_comm (c _) (commonParam N z ^ pole N b)] at he
    simpa only [u,g,sub_mul,mul_sub,Finset.sum_mul,Finset.mul_sum,mul_assoc] using he
  have ht := scalar_zero_of_series hN hk hh hs hz
  funext z
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,restrictH]
  exact sub_eq_zero.mp (congrFun ht z)

end FrameSpan
end MockCoefficients
