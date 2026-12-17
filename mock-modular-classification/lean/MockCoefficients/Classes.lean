module

public import MockCoefficients.Rows
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function

open scoped Classical

variable {ι J : Type} [Fintype ι] [Fintype J]

/-- The contribution of the members of class j, in oldform coordinates.
A label of none contributes to the constant part only. -/
def tag (L : ι → Option J) (u : ι → ℂ) (j : J) (i : ι) :=
  if L i = some j then u i else 0

def forms (F : ι → ℕ → ℂ) (L : ι → Option J) (u : ι → ℂ) (n : ℕ) (j : J) :=
  ∑ i, tag L u j i * F i n

def active (L : ι → Option J) (u : ι → ℂ) :=
  ∀ j, ∃ i, L i = some j ∧ u i ≠ 0

omit [Fintype ι] [Fintype J] in
theorem tag_ne (L : ι → Option J) (u : ι → ℂ) (j : J) (i : ι) :
    tag L u j i ≠ 0 ↔ L i = some j ∧ u i ≠ 0 := by
  simp [tag]

theorem forms_independent {F : ι → ℕ → ℂ} (hf : LinearIndependent ℂ F)
    {L : ι → Option J} {u : ι → ℂ} (ha : active L u) :
    LinearIndependent ℂ fun j n => forms F L u n j := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  let v (i : ι) := ∑ r, c r * tag L u r i
  have vs : ∑ i, v i • F i = 0 := by
    funext n
    have h := congrFun hc n
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,forms,mul_sum,← mul_assoc,
      Pi.zero_apply] at h
    rw [sum_comm] at h
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,v,sum_mul] using h
  obtain ⟨i,hi,hu⟩ := ha j
  have h := Fintype.linearIndependent_iff.mp hf v vs i
  have he : c j * u i = 0 := by simpa [v,tag,hi] using h
  exact (mul_eq_zero.mp he).resolve_right hu

theorem class_sum (F : ι → ℕ → ℂ) (L : ι → Option J) (u : ι → ℂ)
    (t : J → ℂ) (n : ℕ) :
    ∑ j, forms F L u n j * t j =
      ∑ i, u i * (L i).elim 0 t * F i n := by
  simp only [forms, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  cases h : L i with
  | none => simp [tag,h]
  | some j => simp [tag,h]; ring


def offset (a₀ : ℕ → ℂ) (F : ι → ℕ → ℂ) (μ ell A : ι → ℂ) (n : ℕ) :=
  a₀ n + ∑ i, (ell i * A i - μ i) * F i n

def weight (r n : ℕ) : ℂ := (n+1 : ℂ)^(r+1)

/-- Group the oldform correction by twist classes. The offset need only
belong to the polar field, which can itself be transcendental. -/
theorem grouped {E : IntermediateField ℚ ℂ} {F : ι → ℕ → ℂ}
    {a a₀ : ℕ → ℂ} {r : ℕ} {μ ell A C β : ι → ℂ} {L : ι → Option J} {t : J → ℂ}
    (hf : ∀ i n, F i n ∈ E) (ha : ∀ n, a₀ n ∈ E)
    (hc : ∀ i, μ i ∈ E ∧ ell i ∈ E ∧ A i ∈ E ∧ C i ∈ E)
    (hs : ∀ i, β i = A i + C i * (L i).elim 0 t)
    (he : ∀ n, weight r n * a n = a₀ n + ∑ i, (ell i * β i - μ i) * F i n) :
    expansion E a (offset a₀ F μ ell A) (weight r) (forms F L (ell * C)) t := by
  refine ⟨fun n => ?_, fun n => ?_, fun n => ?_, fun n j => ?_, fun n => ?_⟩
  · apply E.add_mem (ha n)
    apply E.sum_mem
    intro i _
    obtain ⟨hm,hl,hA,_⟩ := hc i
    exact E.mul_mem (E.sub_mem (E.mul_mem hl hA) hm) (hf i n)
  · exact E.pow_mem (E.add_mem (natCast_mem _ n) (one_mem _)) (r+1)
  · unfold weight
    exact pow_ne_zero _ (by exact_mod_cast Nat.succ_ne_zero n)
  · apply E.sum_mem
    intro i _
    apply E.mul_mem _ (hf i n)
    unfold tag
    split
    · exact E.mul_mem (hc i).2.1 (hc i).2.2.2
    · exact E.zero_mem
  · rw [he,class_sum,offset,add_assoc,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [hs i,Pi.mul_apply]
    ring

end MockCoefficients
