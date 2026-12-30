module

public import Endoscopy.Recovery
public import Mathlib.GroupTheory.GroupAction.ConjAct

@[expose] public section
noncomputable section
namespace Endoscopy

/-- Connecting homomorphism on the split central quotient.
Clear valuations, ordinary units and the remaining unit at 37. -/
structure Cover where
  J : Type
  U : Type
  lift : Type
  [gj : Group J]
  [gu : CommGroup U]
  δ : J →* U
  π : lift → J
  exactness : ∀ x, δ x = 1 → ∃ y, π y = x
  f : J → ℂ
  nonzero : ∃ j, f j ≠ 0
  units : U → Prop
  at37 : U → Prop
  S : Set J
  finite : S.Finite
  valuations : ∀ j, ∃ a, f (a*j) = f j ∧ units (δ (a*j))
  ordinary : ∀ j, units (δ j) → ∃ b, f (j*b) = f j ∧ at37 (δ (j*b))
  exceptional : ∀ x, at37 x → ∃ c ∈ S, δ c = x

attribute [instance] Cover.gj Cover.gu

theorem Cover.restrict (v : Cover) : ∃ c ∈ v.S, ∃ y, v.f (v.π y * c) ≠ 0 := by
  obtain ⟨j,hj⟩ := v.nonzero
  obtain ⟨a,e,ha⟩ := v.valuations j
  obtain ⟨b,f,hb⟩ := v.ordinary _ ha
  obtain ⟨c,hc,d⟩ := v.exceptional _ hb
  obtain ⟨y,hy⟩ := v.exactness (a*j*b*c⁻¹) (by rw [map_mul,map_inv,d,mul_inv_cancel])
  exact ⟨c,hc,y,by rw [hy,inv_mul_cancel_right,f,e]; exact hj⟩

namespace Ray
variable {q : ℕ} (r : Ray q)

def split (p : ℕ) : Prop := 3 ∣ (r.forms.symm (r.gal (r.frob p))).2.val

def target (p : ℕ) : ConjClasses r.E := ConjClasses.mk (r.r6 (r.frob p))

/-- The spectrum of split simply connected E₆.
The compact condition at 37 and q is fixed before varying s. -/
structure Spectrum where
  cusp : Type
  compact : cusp → Prop
  zero : cusp → Prop
  spherical : cusp → ℕ → Prop
  satake : cusp → ℕ → ConjClasses r.E
  finite : {i | compact i ∧ zero i ∧ ∀ p, outside q p → spherical i p}.Finite

variable {r}
def Spectrum.fixed (v : Spectrum r) (i : v.cusp) : Prop :=
  v.compact i ∧ v.zero i ∧ ∀ p, outside q p → v.spherical i p

def Spectrum.Matches (v : Spectrum r) : Prop :=
  ∃ i, v.fixed i ∧ ∀ p, outside q p → v.satake i p = r.target p

theorem Spectrum.single (v : Spectrum r)
    (h : ∀ F : Finset ℕ, (∀ p ∈ F, outside q p) →
      ∃ i, v.fixed i ∧ ∀ p ∈ F, v.satake i p = r.target p) : v.Matches := by
  classical
  by_contra fail
  have bad (i : {i // v.fixed i}) : ∃ p, outside q p ∧ v.satake i.val p ≠ r.target p := by
    by_contra! ok
    exact fail ⟨i,i.property,ok⟩
  choose p hp using bad
  let : Fintype {i // v.fixed i} := v.finite.fintype
  obtain ⟨i,hi,he⟩ := h (Finset.univ.image p) (by
    intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    exact (hp a).1)
  exact (hp ⟨i,hi⟩).2 (he _ (Finset.mem_image_of_mem p (Finset.mem_univ (⟨i,hi⟩ : {a // v.fixed a}))))

end Ray
end Endoscopy
