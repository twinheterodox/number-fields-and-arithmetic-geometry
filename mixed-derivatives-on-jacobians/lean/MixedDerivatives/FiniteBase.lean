module

public import MixedDerivatives.Ordered

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset

open Jet
variable {R K : Type} [CommRing R] [Field K] {p N l g : ℕ}
    {r : Reduction R K p} {x z : Fin g → R} {s : ℕ → ℕ} {F : Fields R}

variable {O : Type} [CommRing O] {y : Fin g → R}

namespace Germ
variable (t : Germ p N x y O) (r : Reduction R K p)

theorem roots [CharP K p] (hp : p.Prime) (hf : (t.B.map r.map : Set K).Finite) :
    ∀ u ∈ t.B, ∃ v, r.map u = v^p := by
  let : Fact p.Prime := ⟨hp⟩
  let B := t.B.map r.map
  let : Finite B := hf
  let f : B → B := fun x => ⟨(x:K)^p,B.pow_mem x.2 p⟩
  have hi : Function.Injective f := fun a b h =>
    Subtype.ext ((frobenius K p).injective (congrArg Subtype.val h))
  intro u hu
  obtain ⟨v,hv⟩ := Finite.surjective_of_injective hi (⟨r.map u,⟨u,hu,rfl⟩⟩ : B)
  exact ⟨v,congrArg Subtype.val hv.symm⟩

theorem fg [IsDomain R] [CharZero R] (hp : p.Prime) (hf : (t.B.map r.map : Set K).Finite) :
    Field.FG K := by
  let S : Set K := (t.B.map r.map : Set K) ∪ Set.range (r.map ∘ x) ∪ Set.range (r.map ∘ y)
  have hs : S.Finite := (hf.union (Set.finite_range _)).union (Set.finite_range _)
  let E := Subfield.closure S
  have h (u : R) (hu : u ∈ polynomials t.B x y) : r.map u ∈ E := by
    have hb : polynomials t.B x y ≤ E.toSubring.comap r.map := by
      apply Subring.closure_le.mpr
      rintro w ((hw|⟨i,rfl⟩)|⟨i,rfl⟩)
      · exact Subfield.subset_closure (s:=S) (Or.inl (Or.inl ⟨w,hw,rfl⟩))
      · exact Subfield.subset_closure (s:=S) (Or.inl (Or.inr ⟨i,rfl⟩))
      · exact Subfield.subset_closure (s:=S) (Or.inr ⟨i,rfl⟩)
    exact hb hu
  have e (a u : R) (ha : r.map a ∈ E) (hn : r.map a ≠ 0)
      (hu : r.map (a*u) ∈ E) : r.map u ∈ E := by
    have hh := E.div_mem hu ha
    rwa [map_mul,mul_comm,mul_div_cancel_right₀ _ hn] at hh
  have h' (u : R) (hu : u ∈ t.U) : r.map u ∈ E := by
    obtain ⟨a,ha,⟨b,_,hb⟩,hau⟩ := t.regular u hu
    have hh := congrArg r.map hb
    rw [map_mul,map_one] at hh
    exact e a u (h a ha) (left_ne_zero_of_mul_eq_one hh) (h _ hau)
  refine ⟨hs.toFinset,?_⟩
  rw [Set.Finite.coe_toFinset,eq_top_iff]
  intro x _
  obtain ⟨v,rfl⟩ := r.onto x
  obtain ⟨b,hb,hv⟩ := t.generic v
  refine e b v (h' _ b.property) ?_ (h' _ hv)
  intro he
  obtain ⟨w,hw⟩ := (r.kernel _).mp he
  have hh := t.sat hp w (by rw [← hw];exact b.property)
  apply hb
  refine ⟨⟨w,hh⟩,Subtype.ext ?_⟩
  rw [Subring.coe_mul,Subring.coe_natCast]
  exact hw
end Germ
end MixedDerivatives
