module

public import Endoscopy.Filter

@[expose] public section
noncomputable section
namespace Endoscopy
open Finset

def Frequency.pair (u v : Frequency) : Frequency where
  val x := u.val x * v.val x
  unit := by rw [u.unit,v.unit,one_mul]
  shift x y := by rw [u.shift,v.shift]; ring

/-- One term per normalized Jacquet constituent with matching angular
character, with repetitions, including the matching chamber in the index. -/
structure Terms where
  n : ℕ
  u : Fin n → Frequency

open Classical in
def Terms.count (v : Terms) : ℕ := #{i | Trivial (v.u i)}

def Terms.trace (v : Terms) (t : Lattice) : ℂ := ∑ i, (v.u i).val t

/-- Increments at the two places are independent. -/
structure Jacquet where
  fixed : Terms
  varying : Terms
  separate : ∀ t, ∃ l r : Lattice,
    (∀ i, (fixed.u i).val l = (fixed.u i).val t ∧ (fixed.u i).val r = 1) ∧
    (∀ i, (varying.u i).val l = 1 ∧ (varying.u i).val r = (varying.u i).val t)

namespace Jacquet
variable (v : Jacquet)

def trace (t : Lattice) : ℂ := v.fixed.trace t * v.varying.trace t

def count : ℕ := v.fixed.count * v.varying.count

theorem trivialPair (i : Fin v.fixed.n) (j : Fin v.varying.n) :
    Trivial ((v.fixed.u i).pair (v.varying.u j)) ↔
      Trivial (v.fixed.u i) ∧ Trivial (v.varying.u j) := by
  refine ⟨fun h => ?_,fun ⟨l,r⟩ t => by simp [Frequency.pair,l t,r t]⟩
  constructor <;> intro t <;> obtain ⟨x,y,a,b⟩ := v.separate t
  · simpa [Frequency.pair,(a i).1,(b j).1] using h x
  · simpa [Frequency.pair,(a i).2,(b j).2] using h y

theorem extract : Has v.trace v.count := by
  classical
  refine ⟨Fin v.fixed.n × Fin v.varying.n,univ,
    fun p => (v.fixed.u p.1).pair (v.varying.u p.2), fun _ => 1,?_,?_⟩
  · intro t _
    simp [trace,Terms.trace,Fintype.sum_prod_type,Frequency.pair,sum_mul,mul_sum]
    exact sum_comm
  · simp only [count,Terms.count,Fintype.sum_prod_type,coeff,v.trivialPair,
      Nat.cast_mul,← sum_boole]
    simp_rw [sum_mul,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split_ifs <;> simp_all

theorem selected (h : v.count ≠ 0) :
    (∃ i, Trivial (v.fixed.u i)) ∧ (∃ j, Trivial (v.varying.u j)) := by
  classical
  simp [count,Terms.count] at h
  exact h

end Jacquet

namespace Level
variable {D : Level}

/-- Data on the ambient cuspidal list, including the two specified
irreducible normalized inductions. -/
structure Ambient (V : D.Listing) where
  qtype : Cell → Cell → V.I → ℕ
  jac : V.I → Jacquet
  at37 : V.I → Prop
  atS : V.I → Prop
  support37 : ∀ i, (jac i).fixed.count ≠ 0 → at37 i
  supportS : ∀ i, (jac i).varying.count ≠ 0 → atS i
  geom37 : ∀ i, at37 i → (jac i).fixed.count = 6^3 * 2
  geomS : ∀ i, atS i → (jac i).varying.count = 51840

variable {V : D.Listing}

open Classical in
def Ambient.m (a : Ambient V) (i j : Cell) : ℕ :=
  ∑ k, if a.at37 k ∧ a.atS k then V.count (a.qtype i j) k else 0

def Ambient.trace (a : Ambient V) (F : Finset D.Site) (i j : Cell) : Test :=
  V.trace F (a.qtype i j) fun k => (a.jac k).trace

theorem Ambient.extract (a : Ambient V) {F : Finset D.Site} (h : D.isolates F V.image)
    (i j : Cell) : Has (a.trace F i j) (factor * a.m i j) := by
  classical
  have e := V.extract h (a.qtype i j) _ (fun k => (a.jac k).extract)
  have hc : factor * a.m i j =
      ∑ k, (V.count (a.qtype i j) k : ℂ) * (a.jac k).count := by
    rw [m,Nat.cast_sum,mul_sum]
    apply sum_congr rfl
    intro k _
    split
    · next b => rw [Jacquet.count,a.geom37 k b.1,a.geomS k b.2]; norm_num [factor]; ring
    · next b =>
        have hz : (a.jac k).count = 0 := by
          by_contra ne
          exact b ⟨a.support37 k (left_ne_zero_of_mul ne),a.supportS k (right_ne_zero_of_mul ne)⟩
        simp [hz]
  rw [hc]
  exact e

structure Smaller (V : D.Listing) where
  qtype : Cell → V.I → ℕ
  jac : V.I → Jacquet

def Smaller.trace (a : Smaller V) (F : Finset D.Site) (i : Cell) : Test :=
  V.trace F (a.qtype i) fun k => (a.jac k).trace

def Smaller.mass (a : Smaller V) (i : Cell) : ℂ :=
  ∑ k, (V.count (a.qtype i) k : ℂ) * (a.jac k).count

def Smaller.Hit (a : Smaller V) (k : V.I) : Prop :=
  V.image k = D.prescribed ∧ (∃ i, a.qtype i k ≠ 0) ∧ (a.jac k).count ≠ 0

theorem Smaller.exists_hit (a : Smaller V) (h : ∑ i, a.mass i ≠ 0) : ∃ k, a.Hit k := by
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero hi
  have hc : V.count (a.qtype i) k ≠ 0 := by exact_mod_cast left_ne_zero_of_mul hk
  obtain ⟨h1,h2⟩ := V.present _ hc
  exact ⟨k,h1,⟨i,h2⟩,by exact_mod_cast right_ne_zero_of_mul hk⟩

theorem Smaller.extract (a : Smaller V) {F : Finset D.Site} (h : D.isolates F V.image)
    (i : Cell) : Has (a.trace F i) (a.mass i) :=
  V.extract h _ _ fun k => (a.jac k).extract

end Level
end Endoscopy
