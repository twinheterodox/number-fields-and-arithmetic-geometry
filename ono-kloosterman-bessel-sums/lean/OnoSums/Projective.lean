module

public import OnoSums.Frames

@[expose] public section
noncomputable section
namespace OnoSums

variable {U H : Type} (F : U ⊕ H → Frame) (G : Set (U ⊕ H → Mat 2))

/-- A statement on the period matrix entries, before extracting parameters.
Matrices in G are expressed in the separate w,Cw bases. -/
def periodOrbit :=
  ∀ g ∈ G, ∃ R : Paired, Preserves R ∧ ∀ j, paired R (F j).period ((F j).acted (g j))

/-- Surjectivity onto the indicated projective factors. -/
def projectiveProduct :=
  ∀ h : U ⊕ H → Mat 2, (∀ j, (h j).det ≠ 0) →
    (∀ k, h (.inr k) 0 1 = 0 ∧ h (.inr k) 1 0 = 0) →
    ∃ g ∈ G, ∀ j, ∃ s : ℂ, s ≠ 0 ∧ g j = s • h j

def selected := Sum.elim (fun j => (F j).t) (fun i : U => (F (.inl i)).b)

theorem frame_independence (ho : periodOrbit F G) (hp : projectiveProduct G) :
    AlgebraicIndependent A (selected F) := by
  apply rationalPair.independent
  intro y hy
  let t := fun j => y (.inl j)
  let b := Sum.elim (fun i => y (.inr i)) (fun k => (F (.inr k)).b)
  let h := fun j => (F j).upper (t j) (b j)
  have hd (k : H) : h (.inr k) 0 1 = 0 ∧ h (.inr k) 1 0 = 0 := by
    simp [h,Frame.upper,b]
  obtain ⟨g,hg,hs⟩ := hp h (fun j => (F j).det_upper (hy _) _) hd
  obtain ⟨R,hr,ha⟩ := ho g hg
  have hm (j : U ⊕ H) : rationalPair R (F j).t (t j) ∧ rationalPair R (F j).b (b j) := by
    obtain ⟨s,hn,he⟩ := hs j
    apply (F j).parameters_move hn
    rw [← show g j = s • (F j).upper (t j) (b j) from he]
    exact ha j
  refine ⟨R,hr,?_⟩
  rintro (j|i)
  · exact (hm j).1
  · exact (hm (.inl i)).2

theorem replace_parameters [Fintype U] [Fintype H]
    (ho : periodOrbit F G) (hp : projectiveProduct G)
    {x : (U ⊕ H) ⊕ U → ℂ} (hle : gen (selected F) ≤ gen x) :
    AlgebraicIndependent A x := by
  apply full_degree
  rw [← exact_degree (frame_independence F G ho hp)]
  exact trdeg_le_of_injective (IntermediateField.inclusion hle)
    (IntermediateField.inclusion hle).injective

end OnoSums
