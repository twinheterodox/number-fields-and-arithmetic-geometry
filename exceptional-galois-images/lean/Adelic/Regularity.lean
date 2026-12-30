module

public import Adelic.Detect

@[expose] public section
noncomputable section
namespace Adelic

variable {L R : ℕ} {w : Weights} {v : Above L} {F A V : Type} [Group F] [Group A]
  [AddCommGroup V] [Module (Residue v) V] {Z : RootData w v F}
  {C : Curves v.val.p F (Residue v) A}

theorem measure_element (a : F) (e : F ≃* F) :
    measurement (Subgroup.zpowers (e a)) = measurement (Subgroup.zpowers a) := by
  have h := measurement_map (Subgroup.zpowers a) e
  rwa [MonoidHom.map_zpowers] at h

/-- Uniform Lang-Weil bounds for centralizers, in bounded complexity.
The lower bound needs only the identity component. -/
structure Centralizers (Y : Geometry Z C V) (R : ℕ) where
  minimum : ∀ x : F, v.val.kind.rank ≤ Y.central (C.i x)
  lower : ∀ x : F, v.val.p^(Y.central (C.i x)) ≤ R * (measurement (Subgroup.zpowers x)).2
  upper : ∀ x : F, (measurement (Subgroup.zpowers x)).2 ≤ R * v.val.p^(Y.central (C.i x))

theorem Centralizers.regular (Y : Geometry Z C V) (h : Centralizers Y R) (hr : R^2 ≤ L)
    (t : Loops F v.val R) (e : F ≃* F) :
    Y.central (C.i (e (t.u .one))) = v.val.kind.rank := by
  have hp := v.val.prime.pos
  have hl := v.property
  have hi := h.lower (e (t.u .one))
  rw [measure_element] at hi
  apply le_antisymm _ (h.minimum _)
  by_contra! he
  have hu := (Nat.pow_le_pow_right hp he).trans (hi.trans (Nat.mul_le_mul_left R t.upper))
  rw [pow_succ,← mul_assoc,← sq,mul_comm (R^2)] at hu
  have := Nat.le_of_mul_le_mul_left hu (Nat.pow_pos hp)
  omega

structure GroupInput (Z : RootData w v F) (R : ℕ) where
  A : Type
  [group : Group A]
  V : Type
  [add : AddCommGroup V]
  [moduleV : Module (Residue v) V]
  curves : Curves v.val.p F (Residue v) A
  nori : curves.Nori
  data : Geometry Z curves V
  estimates : Centralizers data R

theorem Tower.detection {T : Tower L} {Z : ∀ v, RootData w v (T.F v)}
    (h : ∀ v, GroupInput (Z v) R) (hr : R^2 ≤ L)
    (t : ∀ v, Loops (T.F v) v.val R) : Detects Z t := by
  rintro v Γ ⟨e,he⟩ hs hf
  obtain @⟨_,_,_,_,_,_,hn,Y,hY⟩ := h v
  exact Y.detect hn Γ _ he ((orderOf_injective e.toMonoidHom e.injective _).trans (t v).regular)
    (hY.regular Y hr (t v) e) hs hf

end Adelic
