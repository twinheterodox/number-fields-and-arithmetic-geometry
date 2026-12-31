module

public import Multiplicity.Definitions

@[expose] public section
noncomputable section
namespace Multiplicity
open Finset

def visible (d : D) := univ.filter fun a => dot d a ≠ 0

variable {k : ℕ}

theorem count_visible (d : D) (hd : d ≠ 0) : (visible d).card = 6 := by
  revert d
  decide +kernel

theorem shared (d e : D) (hd : d ≠ 0) (he : e ≠ 0) :
    ∃ a ∈ visible d, a ∈ visible e := by
  by_contra! h
  have eq := card_union_of_disjoint (show Disjoint (visible d) (visible e) from
    disjoint_left.mpr fun a ha => h a ha)
  rw [count_visible d hd, count_visible e he] at eq
  have hle := card_le_univ (visible d ∪ visible e)
  have : Fintype.card D = 9 := by decide
  omega

theorem on_diagonal (x : Labels k) (a : D) :
    pairing x (diagonal a) = dot (total x) a := by
  simp [pairing, diagonal, dot, total, sum_add_distrib, ← sum_mul, Prod.fst_sum, Prod.snd_sum]

theorem sum_diagonal (f : Labels k → ℝ)
    (h : ∀ b, (∀ a, b ≠ diagonal a) → f b = 0) :
    ∑ b, f b = ∑ a : D, f (diagonal a) := by
  refine (sum_subset (subset_univ (univ.image (diagonal (k := k)))) ?_).symm.trans
    (sum_image (fun a _ b _ hab => congrFun hab 0))
  intro b _ hb
  apply h
  exact fun a ha => hb (mem_image.mpr ⟨a, mem_univ _, ha.symm⟩)

end Multiplicity
