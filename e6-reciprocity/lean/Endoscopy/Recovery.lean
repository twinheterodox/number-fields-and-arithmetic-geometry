module

public import Endoscopy.Variation

@[expose] public section
noncomputable section
namespace Endoscopy

/-- Root exponents on the auxiliary cyclic group, with the common
nonzero factor removed. The first two are the ordered simple roots. -/
def residue (l h : ℕ) (i : Fin 13) : ℕ :=
  let t := i.val
  let a := if t < 6 then 3 else if t < 12 then l+1-h else 0
  let v := (a * h^(t%3))%l
  if t%6 < 3 then v else (l-v)%l

theorem distinct {l h : ℕ} (good : (l = 13 ∧ h = 3) ∨ (l = 691 ∧ h = 437)) :
    ∀ i : Fin 13, (residue l h i = residue l h 0 → i = 0) ∧
      (residue l h i = residue l h 1 → i = 1) := by
  rcases good with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

/-- A torus representative for each class. The competing representative
is oriented by the Weyl group of A₂ on the projective factor. -/
structure Pair (C : Type) where
  W : Type
  R : Type
  T : Type
  [gw : Group W]
  [roots : MulAction W R]
  [torus : MulAction W T]
  a : R
  b : R
  adj : R → R → Prop
  simple : adj a b
  orth : ∀ w : W, ∀ i j, adj i j → adj (w • i) (w • j)
  value : T → R → ℂ
  equiv : ∀ w : W, ∀ t r, value (w • t) (w • r) = value t r
  proj : T → C
  plane : ∀ w : W, w • a = a → w • b = b → ∀ t, proj (w • t) = proj t
  x : T
  y : T

attribute [instance] Pair.gw Pair.roots Pair.torus

namespace Pair
variable {C : Type} (p : Pair C)

def ambient : Prop := ∃ w : p.W, w • p.y = p.x

def oriented : Prop :=
  p.value p.y p.a = p.value p.x p.a ∧ p.value p.y p.b = p.value p.x p.b

def transitive : Prop :=
  ∀ i j, p.adj i j → p.value p.x i = p.value p.x p.a → p.value p.x j = p.value p.x p.b →
    ∃ w : p.W, w • p.x = p.x ∧ w • i = p.a ∧ w • j = p.b

theorem recover (t : p.transitive) (e : p.ambient) (h : p.oriented) :
    p.proj p.y = p.proj p.x := by
  obtain ⟨w,hw⟩ := e
  have f (r) : p.value p.x (w • r) = p.value p.y r := hw ▸ p.equiv w p.y r
  obtain ⟨k,hk,ha,hb⟩ := t _ _ (p.orth w _ _ p.simple)
    ((f _).trans h.1) ((f _).trans h.2)
  have he := p.plane (k*w) (by rw [mul_smul,ha]) (by rw [mul_smul,hb]) p.y
  rwa [mul_smul,hw,hk,eq_comm] at he

structure Auxiliary (l : ℕ) where
  h : ℕ
  good : (l = 13 ∧ h = 3) ∨ (l = 691 ∧ h = 437)
  index : p.R → Fin 13
  first : index p.a = 0
  second : index p.b = 1
  uniqueA : ∀ i, index i = 0 → i = p.a
  uniqueB : ∀ i, index i = 1 → i = p.b
  scale : ZMod l
  power : ∀ i j, p.value p.x i = p.value p.x j →
    scale ≠ 0 → residue l h (index i) = residue l h (index j)

theorem six {l : ℕ} (u : p.Auxiliary l) (ne : u.scale ≠ 0) : p.transitive := by
  intro i j _ hi hj
  have a := u.power i p.a hi ne
  have b := u.power j p.b hj ne
  rw [u.first] at a
  rw [u.second] at b
  exact ⟨1,one_smul _ _,by rw [one_smul]; exact u.uniqueA i ((distinct u.good _).1 a),
    by rw [one_smul]; exact u.uniqueB j ((distinct u.good _).2 b)⟩

/-- Coordinates in the three A₂ triangles of the label-three roots
of E₆. The small component has no adjacent pair of this label. -/
structure Nine where
  coord : p.R → Cell → Cell
  large : p.R → Prop
  both : p.value p.x p.a = p.value p.x p.b
  partition : ∀ i j, p.adj i j → p.value p.x i = p.value p.x p.a →
    p.value p.x j = p.value p.x p.a →
    large i ∧ large j ∧ ∀ k, coord i k ≠ coord j k
  triangles : ∀ σ : Cell → Equiv.Perm Cell, ∃ w : p.W, w • p.x = p.x ∧
    ∀ i j, large i → large j → (∀ k, σ k (coord i k) = coord j k) → w • i = j

private theorem moveTwo {a b c d : Cell} (h : a ≠ b) (k : c ≠ d) :
    ∃ e : Equiv.Perm Cell, e a = c ∧ e b = d := by
  let r := Equiv.swap a c
  have hr : r a = c := Equiv.swap_apply_left _ _
  have ne : c ≠ r b := hr ▸ r.injective.ne h
  refine ⟨r.trans (Equiv.swap (r b) d),?_,?_⟩
  · rw [Equiv.trans_apply,hr,Equiv.swap_apply_of_ne_of_ne ne k]
  · exact Equiv.swap_apply_left _ _

theorem ninth (n : p.Nine) : p.transitive := by
  intro i j adj hi hj
  obtain ⟨a,b,h⟩ := n.partition _ _ p.simple rfl n.both.symm
  obtain ⟨u,v,k⟩ := n.partition _ _ adj hi (hj.trans n.both.symm)
  choose σ e using fun x => moveTwo (k x) (h x)
  obtain ⟨w,hw,f⟩ := n.triangles σ
  exact ⟨w,hw,f _ _ u a (fun x => (e x).1),f _ _ v b (fun x => (e x).2)⟩

end Pair
end Endoscopy
