module

public import Endoscopy.Kernel

@[expose] public section
noncomputable section
namespace Endoscopy
open Finset

namespace Determinant
variable (d : Determinant)

theorem sectors : d.Identifies := by
  refine ⟨fun x a b ha hb => ?_,fun x hx => ?_,fun x a b hx ha hb h => ?_,fun x => ?_⟩
  · rw [map_mul,map_mul,d.mul,d.mul,d.left a ha,d.right b hb,zero_add,add_zero]
  · obtain ⟨a,b,ha,hb,e⟩ := d.clear x
    exact ⟨a,b,ha,hb,by rw [map_mul,map_mul,e,hx]; simp⟩
  · rw [map_mul,map_mul,hx,mul_one] at h
    have h1 := d.rationalCube a b ha hb h
    rw [h1,one_mul] at h
    exact ⟨h1,h⟩
  · rw [map_mul,d.mul,d.lift,d.generator]

end Determinant

/-- Matrix coefficients of the local actions on a cuspidal basis.
R sends a basis vector to the next transport. -/
structure Action (h p : Test) where
  d : ℕ
  E : Type
  r : E → E
  b : Cell → Fin d → E
  shift : ∀ i : Cell, i.val < 2 → ∀ k, b (i+1) k = r (b i k)
  op : Lattice → E → E
  coef : E → E → ℂ
  isometry : ∀ x y, coef (r x) (r y) = coef x y
  commute : ∀ t x, op t (r x) = r (op t x)
  full : ∀ t ≥ (1 : Lattice), p t = ∑ i, ∑ k, coef (op t (b i k)) (b i k)
  smaller : ∀ t ≥ (1 : Lattice), h t = ∑ k, coef (op t (b 0 k)) (b 0 k)

def Action.blocks {h p : Test} (a : Action h p) : Blocks h p where
  d := a.d
  entry i k l t := a.coef (a.op t (a.b i k)) (a.b i l)
  cycle i hi k l t := by rw [a.shift i hi,a.shift i hi,a.commute,a.isometry]
  full := a.full
  pullback := a.smaller

end Endoscopy
