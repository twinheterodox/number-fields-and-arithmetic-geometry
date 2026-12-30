module

public import Adelic.Diagonal

@[expose] public section
noncomputable section
namespace Adelic
open Subgroup Polynomial

/-- Matrix model over the prime field. A is the general linear group
over its algebraic closure, G the geometric point group. The curve
at a p-element x is the one-parameter group exp(t log x). -/
structure Curves (p : ℕ) (F k A : Type) [Group F] [Field k] [Group A] [CharP k p] where
  G : Subgroup A
  i : F →* G
  inj : Function.Injective i
  exp : F → k → A
  atOne : ∀ x, x^p = 1 → exp x 1 = (i x).val
  rational : ∀ x, x^p = 1 → ∀ z : ZMod p, exp x (ZMod.castHom (dvd_refl p) k z) ∈ G
  equivariant : ∀ x, x^p = 1 → ∀ a t, exp (a*x*a⁻¹) t =
    (i a).val * exp x t * (i a).val⁻¹
  equations : Set (A → k)
  points : ∀ g, g ∈ G ↔ ∀ f ∈ equations, f g = 0
  bounded : ∀ f ∈ equations, ∀ x, x^p = 1 →
    ∃ P : k[X], P.natDegree < p ∧ ∀ t, P.eval t = f (exp x t)

namespace Curves
variable {p : ℕ} {F k A : Type} [Group F] [Field k] [Group A] [CharP k p]
  [Fact p.Prime] (C : Curves p F k A)

def generated (Γ : Subgroup F) : Subgroup A :=
  closure {y | ∃ x ∈ Γ, x^p = 1 ∧ ∃ t, y = C.exp x t}

theorem inside (Γ : Subgroup F) : C.generated Γ ≤ C.G := by
  apply (closure_le _).mpr
  rintro _ ⟨x,_,hx,t,rfl⟩
  apply (C.points _).mpr
  intro f hf
  obtain ⟨P,hd,he⟩ := C.bounded f hf x hx
  have hz : P = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
      (ZMod.castHom (dvd_refl p) k).injective ?_ (by rwa [ZMod.card])
    intro z
    rw [he]
    exact (C.points _).mp (C.rational x hx z) f hf
  rw [← he,hz,eval_zero]

def envelope (Γ : Subgroup F) : Subgroup C.G := (C.generated Γ).comap C.G.subtype

omit [Fact p.Prime] in
theorem member {Γ : Subgroup F} {u : F} (hu : u ∈ Γ) (hp : u^p = 1) :
    C.i u ∈ C.envelope Γ :=
  Subgroup.subset_closure ⟨u,hu,hp,1,(C.atOne u hp).symm⟩

omit [Fact p.Prime] in
theorem conjugate {Γ : Subgroup F} {g : F} (hg : g ∈ Γ) {a : A} (ha : a ∈ C.generated Γ) :
    (C.i g).val*a*(C.i g).val⁻¹ ∈ C.generated Γ := by
  have h : C.generated Γ ≤ (C.generated Γ).comap (MulAut.conj (C.i g).val).toMonoidHom := by
    apply (closure_le _).mpr
    rintro _ ⟨x,hx,hp,t,rfl⟩
    have hp' : (g*x*g⁻¹)^p = 1 := by rw [conj_pow,hp,mul_one,mul_inv_cancel]
    apply Subgroup.subset_closure
    exact ⟨_,Γ.mul_mem (Γ.mul_mem hg hx) (Γ.inv_mem hg),hp',t,(C.equivariant x hp g t).symm⟩
  exact h ha

omit [Fact p.Prime] in
theorem normalized (Γ : Subgroup F) : Γ.map C.i ≤ normalizer (C.envelope Γ : Set C.G) := by
  rintro _ ⟨g,hg,rfl⟩
  apply mem_normalizer_iff.mpr
  intro x
  refine ⟨fun hx => C.conjugate hg hx,fun hx => ?_⟩
  have h := C.conjugate (Γ.inv_mem hg)
    (show (C.i g).val*x.val*(C.i g).val⁻¹ ∈ C.generated Γ from hx)
  change x.val ∈ C.generated Γ
  simpa only [map_inv,coe_inv,inv_inv,inv_mul_cancel_left,← mul_assoc,inv_mul_cancel,one_mul,
    inv_mul_cancel_right] using h

/-- Nori, On subgroups of GL_n(F_p), Theorem B, in the direction
from rational p-elements of the envelope to the original subgroup. -/
def Nori : Prop :=
  ∀ Γ : Subgroup F, ∀ x : F, x^p = 1 → (C.i x).val ∈ C.generated Γ →
    x ∈ closure {g | g ∈ Γ ∧ g^p = 1}

theorem full [IsSimpleGroup F] (hn : C.Nori) {Γ : Subgroup F} {u : F}
    (hu : orderOf u = p) (he : C.envelope Γ = ⊤) : Γ = ⊤ := by
  let X : Set F := {g | g^p = 1}
  have hm : closure X ≤ Γ := by
    apply (closure_le Γ).mpr
    intro x hx
    have h : C.i x ∈ C.envelope Γ := he.symm ▸ mem_top _
    have hs : closure {g | g ∈ Γ ∧ g^p = 1} ≤ Γ := (closure_le _).mpr (fun _ hy => hy.1)
    exact hs (hn Γ x hx h)
  have hnorm : (closure X).Normal := by
    constructor
    intro x hx g
    have h : closure X ≤ (closure X).comap (MulAut.conj g).toMonoidHom := by
      apply (closure_le _).mpr
      intro y hy
      apply Subgroup.subset_closure
      change (g*y*g⁻¹)^p = 1
      rw [conj_pow,show y^p = 1 from hy,mul_one,mul_inv_cancel]
    exact h hx
  have hne : closure X ≠ ⊥ := by
    intro h
    have hx : u ∈ closure X := Subgroup.subset_closure (show u^p = 1 by rw [← hu,pow_orderOf_eq_one])
    rw [h,mem_bot] at hx
    exact (Fact.out : p.Prime).ne_one (hu.symm.trans (orderOf_eq_one_iff.mpr hx))
  exact top_unique (((IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_left hne).ge.trans hm)

end Curves
end Adelic
