module

public import MockCoefficients.MinorArc

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


namespace Arcs
open Complex Filter MeasureTheory Set
open scoped Topology
variable {m : ℕ} {s : ℕ → ℝ} {α : Fin m → ℝ} {l : ℝ}

def remainder (l : ℝ) (α : Fin m → ℝ) (s : ℝ) :=
  Icc l (l+1) \ ⋃ j, arc (α j) s

theorem inside (hl : ∀ i, α i ∈ Ioo l (l+1)) (hs : Tendsto s atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ i, arc (α i) (s n) ⊆ Icc l (l+1) := by
  refine eventually_all.mpr fun i => ?_
  have ht : Tendsto (fun n => s n ^ 2) atTop (𝓝 0) := by simpa using hs.pow 2
  filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.mpr (hl i).1)),
    ht.eventually (gt_mem_nhds (sub_pos.mpr (hl i).2))] with n hn hn'
  intro x hx
  obtain ⟨h₁,h₂⟩ := abs_le.mp (show |x-α i| ≤ s n ^ 2 from hx)
  exact ⟨by linarith,by linarith⟩

theorem separate (hi : Injective α) (hs : Tendsto s atTop (𝓝 0)) :
    ∀ᶠ n in atTop, Pairwise fun i j => Disjoint (arc (α i) (s n)) (arc (α j) (s n)) := by
  have ht : Tendsto (fun n => s n ^ 2 + s n ^ 2) atTop (𝓝 0) := by
    simpa using (hs.pow 2).add (hs.pow 2)
  have h : ∀ᶠ n in atTop, ∀ i j, i ≠ j → s n ^ 2 + s n ^ 2 < |α i - α j| := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ e => (e hij).elim
    exact (ht.eventually (gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr (hi.ne hij))))).mono
      fun _ e _ => e
  filter_upwards [h] with n hn
  intro i j hij
  refine Set.disjoint_left.mpr fun x h₁ h₂ => (hn i j hij).not_ge ?_
  exact (abs_sub_le _ x _).trans (add_le_add (by rw [abs_sub_comm]; exact h₁) h₂)

theorem partition (k : ℕ) (H : ℂ → ℂ) {v b : ℝ} {n : ℕ} (hv : 0 < v)
    (hn : 2 * Real.pi * n * v^4 = b)
    (hi : ∀ i, arc (α i) v ⊆ Icc l (l+1))
    (hp : Pairwise fun i j => Disjoint (arc (α i) v) (arc (α j) v))
    (hf : IntegrableOn (wave k n b v H) (Icc l (l+1))) :
    ((v:ℂ)^3)⁻¹ * (∫ x in Icc l (l+1), wave k n b v H x) =
      (∑ i, major k b v (amplitude k b (α i) v H) * root (α i) ^ n) +
        minor (wave k n b v H) v (remainder l α v) := by
  have hsub : (⋃ i, arc (α i) v) ⊆ Icc l (l+1) := iUnion_subset hi
  have he := integral_inter_add_sdiff (MeasurableSet.iUnion fun i => measurable_arc (α i) v) hf
  rw [inter_eq_self_of_subset_right hsub,
    integral_iUnion_fintype (fun i => measurable_arc (α i) v) hp
      (fun i => hf.mono_set (hi i))] at he
  rw [← he,mul_add,Finset.mul_sum]
  exact congrArg (· + minor (wave k n b v H) v (remainder l α v))
    (Finset.sum_congr rfl fun i _ => one_arc k H (α i) b v hv hn)

end Arcs

end MockCoefficients
