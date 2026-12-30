module

public import Adelic.Nilpotent

@[expose] public section
noncomputable section
namespace Adelic
open Subgroup
open scoped commutatorElement

variable {U H k : Type} [Group U] [Group H] [Field k] {r : ℕ}

/-- The leading term of the Chevalley commutator relation with one
simple argument. Nonsimple coordinates are ordered by height. -/
structure Positive (U k : Type) [Group U] [Field k] (r : ℕ) where
  π : U →* Multiplicative (Fin r → k)
  R : Type
  N : ℕ
  ht : R → Fin N
  x : R → k → U
  kernel : π.ker ≤ closure {u | ∃ a t, 1 < (ht a).val ∧ u = x a t}
  leading : ∀ a, 1 < (ht a).val → ∃ b c : R, ∃ m : k, m ≠ 0 ∧ ∀ t : k,
    ∃ y ∈ closure {u | ∃ d v, ht a < ht d ∧ u = x d v},
      ⁅x b 1,x c t⁆ = x a (m*t) * y

theorem Positive.derived (P : Positive U k r) : P.π.ker ≤ commutator U := by
  refine P.kernel.trans ((closure_le _).mpr ?_)
  rintro _ ⟨a,t,ha,rfl⟩
  suffices h : ∀ h : Fin P.N, ∀ b, P.ht b = h → 1 < h.val → ∀ v, P.x b v ∈ commutator U from
    h _ a rfl ha t
  intro h
  induction h using WellFoundedGT.induction with
  | ind h ih =>
    rintro b rfl hb v
    obtain ⟨i,j,m,hm,he⟩ := P.leading b hb
    obtain ⟨y,hy,hy'⟩ := he (v/m)
    rw [mul_div_cancel₀ _ hm] at hy'
    have hm' : y ∈ commutator U := by
      refine (closure_le _).mpr ?_ hy
      rintro _ ⟨d,u,hd,rfl⟩
      exact ih _ hd d rfl (hb.trans hd) u
    apply ((commutator U).mul_mem_cancel_right hm').mp
    rw [← hy']
    exact commutator_mem_commutator (mem_top (P.x i 1)) (mem_top (P.x j (v/m)))

structure Borel (H k : Type) [Group H] [Field k] (r : ℕ) where
  T : Subgroup H
  U : Subgroup H
  [nilpotent : Group.IsNilpotent U]
  positive : Positive U k r
  chars : T → (Fin r → kˣ)
  onto : Function.Surjective chars
  act : ∀ t : T, ∀ u : U, ∃ b : U, b.val = t.val*u.val*t.val⁻¹ ∧
    ∀ j, (positive.π b).toAdd j = chars t j * (positive.π u).toAdd j
  dimension : U → ℕ
  ambient : ℕ
  drop : ∀ u : U, ∀ j, (positive.π u).toAdd j = 0 → dimension u < ambient

attribute [instance] Borel.nilpotent

/-- An overgroup of the torus and a regular element of the radical
contains the entire Borel. Dimension here means Borel orbit dimension. -/
theorem Borel.enlarge [Infinite k] (B : Borel H k r) (D : Subgroup H) (ht : B.T ≤ D)
    (a : B.U) (ha : a.val ∈ D) (hd : B.ambient ≤ B.dimension a) : B.T ⊔ B.U ≤ D := by
  have h : D.comap B.U.subtype = ⊤ := by
    apply coord_full B.positive.π _ B.positive.derived
    refine coordinate_span B.positive.π _ a (fun j he => (B.drop a j he).not_ge hd) ?_
    intro x
    obtain ⟨t,rfl⟩ := B.onto x
    obtain ⟨b,hb,hb'⟩ := B.act t a
    have hm := ht t.property
    exact ⟨b,show b.val ∈ D by rw [hb]; exact D.mul_mem (D.mul_mem hm ha) (D.inv_mem hm),hb'⟩
  refine sup_le ht ?_
  intro x hx
  have hm : (⟨x,hx⟩ : B.U) ∈ D.comap B.U.subtype := by rw [h]; trivial
  exact hm

end Adelic
