module

public import Adelic.Lattice

@[expose] public section
noncomputable section
namespace Adelic
open Subgroup

variable {PiG H G A : Type} [Group PiG] [Group H] [Group G] [Group A]
  {N : Subgroup PiG} [N.Normal] {ι : H →* G} {j : G →* A}
  {lin : PiG →* A} {geom : N →* H}

/-- Zariski closure in the faithful representation. The field group
G has trivial centre and no outer algebraic automorphisms. -/
structure ClosureData (lin : PiG →* A) (geom : N →* H) (ι : H →* G) (j : G →* A) where
  faithful : Function.Injective j
  includeH : Function.Injective ι
  restriction : ∀ n : N, lin n = j (ι (geom n))
  algebraic : Subgroup A → Prop
  closed : algebraic j.range
  conjugates : ∀ a : A, ∀ D, algebraic D → algebraic (D.comap (MulAut.conj a).toMonoidHom)
  dense : ∀ D, algebraic D → N.map lin ≤ D → j.range ≤ D
  inner : ∀ a ∈ normalizer (j.range : Set A), ∃ g : G,
    ∀ y : G, a * j y * a⁻¹ = j g * j y * (j g)⁻¹
  center : ∀ g h : G, (∀ y : G, j g * j y * (j g)⁻¹ = j h * j y * (j h)⁻¹) → g = h

namespace ClosureData
variable (D : ClosureData lin geom ι j)
include D

theorem normalizes (x : PiG) : lin x ∈ normalizer (j.range : Set A) := by
  have stable (a : PiG) (y : A) (hy : y ∈ j.range) : lin a * y * (lin a)⁻¹ ∈ j.range := by
    apply D.dense _ (D.conjugates (lin a) _ D.closed) _ hy
    rintro _ ⟨n,hn,rfl⟩
    change lin a * lin n * (lin a)⁻¹ ∈ j.range
    rw [← map_inv,← map_mul,← map_mul]
    let b : N := ⟨_,Subgroup.Normal.conj_mem n hn a⟩
    exact ⟨_,(D.restriction b).symm⟩
  apply mem_normalizer_iff.mpr
  intro y
  refine ⟨stable x y,fun h => ?_⟩
  simpa only [map_inv,inv_inv,inv_mul_cancel_left,← mul_assoc,inv_mul_cancel,one_mul,
    inv_mul_cancel_right] using stable x⁻¹ _ h

theorem representative (hs : Function.Surjective geom)
    (hl : ∀ g : G, (∀ h : H, ∃ b : H, ι h * g = g * ι b) → g ∈ ι.range)
    (x : PiG) : ∃ b : H, ∀ y : G,
      lin x * j y * (lin x)⁻¹ = j (ι b) * j y * (j (ι b))⁻¹ := by
  obtain ⟨g,hg⟩ := D.inner _ (D.normalizes x)
  suffices g ∈ ι.range by
    obtain ⟨b,rfl⟩ := this
    exact ⟨b,hg⟩
  apply hl
  intro h
  obtain ⟨n,rfl⟩ := hs h
  let b : N := ⟨_,Subgroup.Normal.conj_mem _ n.property x⁻¹⟩
  refine ⟨geom b,D.faithful ?_⟩
  rw [map_mul,map_mul,← eq_mul_inv_iff_mul_eq,← hg,
    ← D.restriction,← D.restriction]
  change lin n = lin x * lin (x⁻¹ * n.val * (x⁻¹)⁻¹) * (lin x)⁻¹
  rw [map_mul,map_mul,map_inv,inv_inv]
  group

theorem extend (hs : Function.Surjective geom)
    (hl : ∀ g : G, (∀ h : H, ∃ b : H, ι h * g = g * ι b) → g ∈ ι.range) :
    ∃ f : PiG →* H, (∀ n : N, f n = geom n) ∧ ∀ x y,
      lin x * j y * (lin x)⁻¹ = j (ι (f x)) * j y * (j (ι (f x)))⁻¹ := by
  choose u hu using D.representative hs hl
  have ho : u 1 = 1 := by
    apply D.includeH
    apply D.center
    intro y
    rw [← hu,map_one,map_one,map_one]
  have hm (x z : PiG) : u (x*z) = u x * u z := by
    apply D.includeH
    apply D.center
    intro y
    rw [← hu,map_mul,map_mul,map_mul]
    calc
      _ = lin x * (lin z * j y * (lin z)⁻¹) * (lin x)⁻¹ := by group
      _ = lin x * j (ι (u z) * y * (ι (u z))⁻¹) * (lin x)⁻¹ := by
        rw [hu,map_mul,map_mul,map_inv]
      _ = _ := by rw [hu,map_mul,map_mul,map_inv]; group
  refine ⟨⟨⟨u,ho⟩,hm⟩,?_,hu⟩
  intro n
  change u n = _
  apply D.includeH
  apply D.center
  intro y
  rw [← hu,D.restriction]

omit [N.Normal] in
theorem unique {f f' : PiG →* H}
    (hf : ∀ x y, lin x * j y * (lin x)⁻¹ = j (ι (f x)) * j y * (j (ι (f x)))⁻¹)
    (hf' : ∀ x y, lin x * j y * (lin x)⁻¹ = j (ι (f' x)) * j y * (j (ι (f' x)))⁻¹) :
    f = f' := MonoidHom.ext fun x => D.includeH
      (D.center _ _ fun y => (hf x y).symm.trans (hf' x y))

omit [N.Normal] in
theorem continuous [TopologicalSpace PiG] [TopologicalSpace H] [CompactSpace H]
    [TopologicalSpace A] [T2Space A] [IsTopologicalGroup A]
    (hj : Continuous (j.comp ι)) (hc : Continuous lin) {f : PiG →* H}
    (hf : ∀ x y, lin x * j y * (lin x)⁻¹ = j (ι (f x)) * j y * (j (ι (f x)))⁻¹) :
    Continuous f := by
  let c : H → G → A := fun h y => j (ι h) * j y * (j (ι h))⁻¹
  have hi : Function.Injective c := fun a b he => D.includeH (D.center _ _ (congrFun he))
  have hh : Continuous c := continuous_pi fun _ => (hj.mul continuous_const).mul hj.inv
  apply (hh.isClosedEmbedding hi).isEmbedding.continuous_iff.mpr
  apply continuous_pi
  intro y
  change Continuous (fun x => j (ι (f x)) * j y * (j (ι (f x)))⁻¹)
  simp_rw [← hf]
  exact (hc.mul continuous_const).mul hc.inv

end ClosureData
end Adelic
