module

public import Multiplicity.Witness

@[expose] public section
noncomputable section
namespace Multiplicity

variable {k n h : ℕ}

theorem twice {x : ZMod n} (hn : n = 133 ∨ n = 247) (hx : 2*x = 0) : x = 0 := by
  have inv : ∃ d : ZMod n, d*2 = 1 := by
    rcases hn with rfl | rfl
    · exact ⟨67, by decide⟩
    · exact ⟨124, by decide⟩
  obtain ⟨d,hd⟩ := inv
  simpa [← mul_assoc, hd] using congrArg (d * ·) hx

theorem Supply.choose (a : Supply n h) (k : ℕ) :
    ∃ f : Marks k, a.realizes f := by
  have hn : n = 133 ∨ n = 247 := a.allowed.imp And.left And.left
  have hd : n ∣ 1729 := by rcases hn with rfl | rfl <;> decide
  let e := Set.Infinite.natEmbedding _ (a.chebotarev 1729 hd rfl)
  let f : Marks k := {
    n := n, h := h, allowed := a.allowed
    p := fun i => (e i.val).val
    distinct := fun _ _ H => Fin.ext (e.injective (Subtype.ext H))
    prime := fun i => (e i.val).property.1
    large := fun i => (e i.val).property.2.1
    action := fun i => (e i.val).property.2.2.1
    inversion := fun i => (e i.val).property.2.2.2.1 }
  refine ⟨f,rfl,rfl,fun i => (e i.val).property.2.2.2.2.1,?_,?_,?_⟩
  · exact fun u => Finset.sum_eq_zero (fun i _ => twice hn ((e i.val).property.2.2.2.2.2 u))
  · intro i z
    exact ⟨fun j => if j = i then z else 0, by simp [ray], fun j hj => ite_eq_right hj⟩
  · intro x
    simp [ray, Finset.mul_sum]

end Multiplicity
