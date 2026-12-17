module

public import MockCoefficients.PolarUniqueness

@[expose] public section
noncomputable section
namespace MockCoefficients
open Function


namespace Coordinates
open Complex Arcs
open UpperHalfPlane hiding I
open scoped Matrix MatrixGroups Modular ModularForm Classical

open Filter
variable {K : IntermediateField ℚ ℂ} {F : ℍ → ℂ}

/-- A common finite set of frequencies suffices. Any enlargement is allowed,
so expansions may be added without choosing a common period first. -/
theorem Over.expand (h : Over K F) :
    ∃ s : Finset ℚ, (∀ t ∈ s, 0 < t) ∧
      ∀ u : Finset ℚ, s ⊆ u → ∃ c : ℚ → ℂ, (∀ t, c t ∈ K) ∧
        IsBoundedAtImInfty (F - principalSum u c) := by
  induction h with
  | bounded hb =>
    refine ⟨∅,by simp,fun u _ => ⟨fun _ => 0,fun _ => K.zero_mem,?_⟩⟩
    rwa [show principalSum u (fun _ => 0) = 0 by ext; simp [principalSum],sub_zero]
  | @term r hr =>
    refine ⟨{r},by simpa,fun u hu => ⟨fun t => if t = r then 1 else 0,?_,?_⟩⟩
    · intro t
      by_cases h : t = r <;> simp [h]
    · have hru := hu (Finset.mem_singleton_self r)
      have he : principalSum u (fun t => if t = r then 1 else 0) = exponential r := by
        funext z
        simp [principalSum,ite_mul,hru]
      rw [he,sub_self]
      exact const_boundedAtFilter _ 0
  | @add f g _ _ hf hg =>
    obtain ⟨s,hs,hf⟩ := hf
    obtain ⟨t,ht,hg⟩ := hg
    refine ⟨s ∪ t,fun r hr => (Finset.mem_union.mp hr).elim (hs r) (ht r),fun u hu => ?_⟩
    obtain ⟨a,ha,ba⟩ := hf u (Finset.subset_union_left.trans hu)
    obtain ⟨b,hb,bb⟩ := hg u (Finset.subset_union_right.trans hu)
    refine ⟨a+b,fun r => K.add_mem (ha r) (hb r),?_⟩
    have he : principalSum u (a+b) = principalSum u a + principalSum u b := by
      funext z
      simp [principalSum,add_mul,Finset.sum_add_distrib]
    rw [he,show f+g-(principalSum u a + principalSum u b) =
      f - principalSum u a + (g - principalSum u b) by abel]
    exact BoundedAtFilter.add ba bb
  | @smul a f ha _ hf =>
    obtain ⟨s,hs,hf⟩ := hf
    refine ⟨s,hs,fun u hu => ?_⟩
    obtain ⟨b,hb,bb⟩ := hf u hu
    refine ⟨a • b,fun r => K.mul_mem ha (hb r),?_⟩
    have he : principalSum u (a • b) = a • principalSum u b := by
      funext z
      simp [principalSum,mul_assoc,Finset.mul_sum]
    rw [he,← smul_sub]
    exact BoundedAtFilter.smul a bb

end Coordinates

end MockCoefficients
