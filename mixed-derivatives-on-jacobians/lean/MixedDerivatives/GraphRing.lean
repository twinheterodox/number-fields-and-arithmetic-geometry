module

public import MixedDerivatives.Thick
public import Mathlib.RingTheory.Smooth.Field

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset

namespace Jet
variable {R K : Type*} [CommRing R] [Field K] {p : ℕ} [CharP K p] [Fact p.Prime]
    (r : Reduction R K p)

def pairs : Subring (R × R) :=
  (r.map.comp (RingHom.snd R R)).eqLocus
    ((frobenius K p).comp (r.map.comp (RingHom.fst R R)))

theorem pairs_iff (a b : R) : (a,b) ∈ pairs r ↔ r.map b = r.map a ^ p := Iff.rfl

def pair (a : R) : pairs r := ⟨(a,a^p),(pairs_iff r _ _).mpr (map_pow r.map _ _)⟩

def left : pairs r →+* R := (RingHom.fst R R).comp (pairs r).subtype

def right : pairs r →+* R := (RingHom.snd R R).comp (pairs r).subtype

theorem pair_rel (a : pairs r) : r.map (right r a) = r.map (left r a)^p := a.2

theorem pair_ext (a b : pairs r) (h : left r a = left r b) (h' : right r a = right r b) :
    a = b := Subtype.ext (Prod.ext h h')

abbrev Graph := (pairs r) ⧸ (Ideal.span {(p:pairs r)})

def proj : pairs r →+* Graph r := Ideal.Quotient.mk _

theorem proj_zero (a : pairs r) : proj r a = 0 ↔ (p:pairs r) ∣ a := by
  rw [proj,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]

def quotient : Graph r →+* K := Ideal.Quotient.lift _ (r.map.comp (left r)) (by
  intro a ha
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ha
  rw [RingHom.comp_apply,map_mul,map_natCast,r.kernel]
  exact dvd_mul_right ..)

theorem quotient_proj (a : pairs r) : quotient r (proj r a) = r.map (left r a) := rfl

theorem onto_graph : Function.Surjective (quotient r) := by
  intro u
  obtain ⟨a,rfl⟩ := r.onto u
  exact ⟨proj r (pair r a),rfl⟩

theorem quotient_nil : IsNilpotent (RingHom.ker (quotient r)) := by
  have hp : p.Prime := Fact.out
  have h (a : pairs r) (ha : quotient r (proj r a) = 0) :
      ∃ x y : R, left r a = p*x ∧ right r a = p*y := by
    rw [quotient_proj] at ha
    have hh := pair_rel r a
    rw [ha,zero_pow hp.ne_zero] at hh
    exact ⟨_,_,((r.kernel _).mp ha).choose_spec,((r.kernel _).mp hh).choose_spec⟩
  refine ⟨2,?_⟩
  change (RingHom.ker (quotient r))^2 = ⊥
  rw [sq (RingHom.ker _),eq_bot_iff,Ideal.mul_le]
  intro u hu v hv
  obtain ⟨a,rfl⟩ := (show Function.Surjective (proj r) from Ideal.Quotient.mk_surjective) u
  obtain ⟨b,rfl⟩ := (show Function.Surjective (proj r) from Ideal.Quotient.mk_surjective) v
  obtain ⟨x,y,hx,hy⟩ := h a hu
  obtain ⟨w,z,hw,hz⟩ := h b hv
  change proj r a * proj r b = 0
  rw [← map_mul,proj_zero]
  have he : ((p:R)*x*w,(p:R)*y*z) ∈ pairs r := by
    rw [pairs_iff]
    simp only [map_mul,map_natCast,CharP.cast_eq_zero K p,zero_mul,zero_pow hp.ne_zero]
  refine ⟨⟨_,he⟩,pair_ext r _ _ ?_ ?_⟩
  · rw [map_mul,map_mul,hx,hw,map_natCast]
    change (p:R)*x*(p*w) = (p:R)*((p:R)*x*w)
    ring
  · rw [map_mul,map_mul,hy,hz,map_natCast]
    change (p:R)*y*(p*z) = (p:R)*((p:R)*y*z)
    ring
end Jet
end MixedDerivatives
