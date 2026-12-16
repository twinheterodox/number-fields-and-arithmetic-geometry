module

public import MixedDerivatives.Germ

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset

open Jet
variable {R K : Type} [CommRing R] [Field K] {p N l g : ℕ}
    {r : Reduction R K p} {x z : Fin g → R} {s : ℕ → ℕ} {F : Fields R}

variable {O : Type} [CommRing O] {y : Fin g → R}

namespace Germ
variable (t : Germ p N x y O)

include t in
theorem distinct_under {A : Type} [CommRing A] [Nontrivial A] (π : R →+* A) :
    Function.Injective (π ∘ x) := by
  intro i j hij
  by_contra hn
  obtain ⟨v,_,hv⟩ := t.distinct i j hn
  have hh := congrArg π hv
  change π (x i) = π (x j) at hij
  rw [map_mul,map_sub,hij,sub_self,zero_mul,map_one] at hh
  exact zero_ne_one hh

theorem generated {A : Type} [CommRing A] [IsDomain A] (π : R →+* A)
    (D : Derivation ℤ A A) (hb : ∀ u ∈ t.B, D (π u) = 0)
    (hz : ∀ i, z i * y i = 1) (hx : ∀ i, D (π (x i)) = 0)
    (hπ : ∀ u : t.U, ¬ (p:t.U) ∣ u → π u ≠ 0) (w : R) :
    D (π w) = 0 := by
  have hy (i : Fin g) : D (π (y i)) = 0 := by
    have he := congrArg π (t.relation i)
    rw [map_pow,map_sub,map_pow,map_one] at he
    have hz' := congrArg π (hz i)
    rw [map_mul,map_one] at hz'
    have h := ordinate_rule D he hz'
    rw [hx,mul_zero,mul_zero] at h
    obtain ⟨a,_,ha⟩ := t.odd
    have hh := congrArg π ha
    rw [map_mul,map_ofNat,map_one] at hh
    exact (mul_eq_zero.mp h).resolve_left (left_ne_zero_of_mul_eq_one hh)
  have hpoly (a : R) (ha : a ∈ polynomials t.B x y) : D (π a) = 0 := by
    unfold polynomials at ha
    induction ha using Subring.closure_induction with
    | mem a h =>
      rcases h with ((h|⟨i,rfl⟩)|⟨i,rfl⟩)
      · exact hb a h
      · exact hx i
      · exact hy i
    | zero => rw [map_zero,map_zero]
    | one => rw [map_one,D.map_one_eq_zero]
    | add a b _ _ ih ik => rw [map_add,map_add,ih,ik,zero_add]
    | neg a _ ih => rw [map_neg,map_neg,ih,neg_zero]
    | mul a b _ _ ih ik => rw [map_mul,Derivation.leibniz,ih,ik,smul_zero,smul_zero,zero_add]
  have hu (a : R) (ha : a ∈ t.U) : D (π a) = 0 := by
    obtain ⟨b,hb,⟨c,_,hc⟩,hab⟩ := t.regular a ha
    have hh := congrArg π hc
    rw [map_mul,map_one] at hh
    have h := hpoly _ hab
    rw [map_mul,Derivation.leibniz,hpoly _ hb,smul_zero,add_zero,smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (left_ne_zero_of_mul_eq_one hh)
  obtain ⟨b,hb,hb'⟩ := t.generic w
  have h := hu _ hb'
  rw [map_mul,Derivation.leibniz,hu _ b.property,smul_zero,add_zero,smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (hπ b hb)

variable [IsDomain R] [CharZero R]

theorem divisor [CharP K p] (r : Reduction R K p) (hp : p.Prime) (hs : N = 2*g+1)
    (hu : ∀ a : ℕ, ¬p ∣ a → IsUnit (a:R))
    (hz : ∀ i, z i*y i = 1) (hb : ∀ u ∈ t.B, ∃ v, r.map u = v^p) :
    Divisor N r x z := by
  refine ⟨hs,hu,t.distinct_under r.map,fun i => ?_,?_⟩
  · rw [← t.relation,← mul_pow,hz,one_pow]
  intro D hx
  have hπ (u : t.U) (h : ¬(p:t.U) ∣ u) : r.map u ≠ 0 := by
    intro he
    obtain ⟨b,hb⟩ := (r.kernel _).mp he
    have hbu := t.sat hp b (by rw [← hb];exact u.property)
    apply h
    refine ⟨⟨b,hbu⟩,Subtype.ext ?_⟩
    rw [Subring.coe_mul,Subring.coe_natCast]
    exact hb
  ext w
  obtain ⟨v,rfl⟩ := r.onto w
  apply t.generated r.map D _ hz hx hπ
  intro a ha
  obtain ⟨b,hb⟩ := hb a ha
  rw [hb,constant_p hp]
end Germ
end MixedDerivatives
