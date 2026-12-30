module

public import Endoscopy.Jacquet

@[expose] public section
noncomputable section
namespace Endoscopy
open Finset

/-- Matrices of the three determinant blocks in bases transported by a
diagonal unit. Local operators commute with translation by this unit. -/
structure Blocks (h p : Test) where
  d : ℕ
  entry : Cell → Fin d → Fin d → Test
  cycle : ∀ i : Cell, i.val < 2 → ∀ r c t, entry (i+1) r c t = entry i r c t
  full : ∀ t ≥ (1 : Lattice), p t = ∑ i, ∑ r, entry i r r t
  pullback : ∀ t ≥ (1 : Lattice), h t = ∑ r, entry 0 r r t

theorem blocks {h p : Test} (b : Blocks h p) (t : Lattice) (ht : 1 ≤ t) :
    3 * h t = p t := by
  have he (i : Cell) : ∑ r, b.entry i r r t = h t := by
    rw [b.pullback t ht]
    apply sum_congr rfl
    intro r _
    fin_cases i
    · rfl
    · exact b.cycle 0 (by decide) r r t
    · exact (b.cycle 1 (by decide) r r t).trans (b.cycle 0 (by decide) r r t)
  rw [b.full t ht]
  simp [he,Cell]

/- Once the linear list is recognized, each chamber gives the
geometric-lemma count for a full induction, regardless of reducibility on H. -/
namespace Level
variable {D : Level} {V : D.Listing} {p : Smaller V}

structure LinearSource (p : Smaller V) where
  predicted : V.I
  image : V.image predicted = D.prescribed
  one : V.mult predicted = 1
  types : ∀ j, p.qtype j predicted = 1
  at37 : (p.jac predicted).fixed.count = 144 * 3
  atS : (p.jac predicted).varying.count = 240 * (6^3)

theorem LinearSource.mass (b : LinearSource p)
    (only : ∀ k, V.image k = D.prescribed → (∃ i, p.qtype i k ≠ 0) → k = b.predicted)
    (i : Cell) : p.mass i = factor := by
  classical
  unfold Smaller.mass
  rw [sum_eq_single b.predicted]
  · simp [Listing.count,b.image,b.one,b.types,Jacquet.count,b.at37,b.atS,factor]
    norm_num
  · intro k _ hk
    have hz : V.count (p.qtype i) k = 0 := by
      by_contra ne
      obtain ⟨f,g⟩ := V.present _ ne
      exact hk (only k f ⟨i,g⟩)
    simp [hz]
  · simp

theorem sector {V' : D.Listing} {h : Smaller V'} (b : LinearSource p)
    (only : ∀ k, V.image k = D.prescribed → (∃ i, p.qtype i k ≠ 0) → k = b.predicted)
    {F : Finset D.Site} (hh : D.isolates F V'.image) (hp : D.isolates F V.image)
    (B : ∀ i, Blocks (h.trace F i) (p.trace F i)) :
    ∑ i, h.mass i = factor := by
  have eq (i : Cell) : 3 * h.mass i = factor :=
    (((h.extract hh i).scale 3).unique (p.extract hp i) (blocks (B i))).trans (b.mass only i)
  rw [Fin.sum_univ_three]
  linear_combination (eq 0 + eq 1 + eq 2) / 3

variable {A : D.Lists}
structure Traces (A : D.Lists) where
  u : Cube
  g : Ambient A.g
  h : Smaller A.h
  j : Smaller A.j
  p : Smaller A.p

def Traces.Forces (d : Traces A) : Prop :=
  oneApart (row d.g.m) ∧ (∑ i, row d.g.m i) % 3 ≠ 0 ∧
  (∃ k, d.h.Hit k) ∧ (∃ k, d.j.Hit k)

theorem Traces.force_cusps (d : Traces A) {F : Finset D.Site} (good : A.good F)
    (a : Stabilization d.u (d.g.trace F) (d.h.trace F))
    (b : Stabilization d.u (fun i j => d.g.trace F j i) (d.j.trace F))
    (mass : ∑ i, d.h.mass i = factor) : d.Forces := by
  have ha := compare a (d.g.extract good.1) _ (d.h.extract good.2.1)
  rw [mass] at ha
  obtain ⟨hr,ht,hj⟩ := force d.g.m d.u.z d.u.sum (unitWeight a.norm ha)
  have hf : factor ≠ 0 := by norm_num [factor]
  refine ⟨hr,ht,d.h.exists_hit (mass ▸ hf),d.j.exists_hit ?_⟩
  intro zero
  have hb := compare b (m := fun i j => d.g.m j i)
    (fun i j => d.g.extract good.1 j i) _ (d.j.extract good.2.2.1)
  rw [zero,mul_zero] at hb
  exact hj ((mul_eq_zero.mp hb).resolve_left hf)

end Level
end Endoscopy
