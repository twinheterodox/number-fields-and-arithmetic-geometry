module

public import MixedDerivatives.GraphRing

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset

namespace Jet
variable {R K : Type*} [CommRing R] [Field K] {p : ℕ} [CharP K p] [Fact p.Prime]
    (r : Reduction R K p)

theorem graph_section [Field.FG K] :
    ∃ σ : K →+* Graph r, ∀ x, quotient r (σ x) = x := by
  have hp : p.Prime := Fact.out
  let : Nontrivial (Graph r) := Function.Surjective.nontrivial (onto_graph r)
  let : CharP (Graph r) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast (proj r) p,proj_zero])
  let : Algebra (ZMod p) K := (ZMod.castHom (dvd_refl p) K).toAlgebra
  let : Algebra (ZMod p) (Graph r) := (ZMod.castHom (dvd_refl p) (Graph r)).toAlgebra
  have : Algebra.EssFiniteType (ZMod p) K := by
    obtain ⟨s,hs⟩ := Field.FG.finitely_generated (L:=K)
    refine IntermediateField.fg_top_iff.mp ⟨s,?_⟩
    let E := IntermediateField.adjoin (ZMod p) (s:Set K)
    have he : Subfield.closure (s:Set K) ≤ E.toSubfield :=
      Subfield.closure_le.mpr (IntermediateField.subset_adjoin _ _)
    rw [hs] at he
    exact top_le_iff.mp (fun _ _ => he (Subfield.mem_top _))
  let f : Graph r →ₐ[ZMod p] K := {
    toRingHom := quotient r
    commutes' := fun a => by
      rw [← ZMod.natCast_zmod_val a]
      simp only [map_natCast]
      exact map_natCast (quotient r) _ }
  let g := AlgHom.id (ZMod p) K
  exact ⟨(Algebra.FormallySmooth.liftOfSurjective g f (onto_graph r) (quotient_nil r)).toRingHom,
    Algebra.FormallySmooth.liftOfSurjective_apply g f (onto_graph r) (quotient_nil r)⟩

theorem corrected (σ : K →+* Graph r) (hσ : ∀ x, quotient r (σ x) = x) (x : R) :
    ∃ a : pairs r, left r a = x ∧ proj r a = σ (r.map x) := by
  obtain ⟨a,ha⟩ := (show Function.Surjective (proj r) from Ideal.Quotient.mk_surjective) (σ (r.map x))
  have hh : r.map (left r a-x) = 0 := by
    rw [map_sub,← quotient_proj,ha,hσ,sub_self]
  obtain ⟨v,hv⟩ := (r.kernel _).mp hh
  refine ⟨a-p*pair r v,?_,?_⟩
  · rw [map_sub,map_mul,map_natCast,show left r (pair r v) = v from rfl,← hv,sub_sub_cancel]
  · rw [map_sub,(proj_zero r _).mpr (dvd_mul_right _ _),sub_zero,ha]

theorem agrees [IsDomain R] [CharZero R] (a b : pairs r)
    (h : left r a = left r b) (he : proj r a = proj r b) :
    red p (right r a) = red p (right r b) := by
  have hp : p.Prime := Fact.out
  rw [← sub_eq_zero,← map_sub,proj_zero] at he
  obtain ⟨v,hv⟩ := he
  have hh := congrArg (left r) hv
  rw [map_sub,map_mul,h,sub_self,map_natCast] at hh
  have hv' := (mul_eq_zero.mp hh.symm).resolve_left
    (Nat.cast_ne_zero.mpr hp.ne_zero : (p:R) ≠ 0)
  have ht := pair_rel r v
  rw [hv',map_zero,zero_pow hp.ne_zero] at ht
  rw [← sub_eq_zero,← map_sub,← map_sub,red_zero,hv,map_mul,map_natCast,sq]
  exact mul_dvd_mul_left _ ((r.kernel _).mp ht)
end Jet
namespace Jet
variable {R K : Type*} [CommRing R] [Field K] {p : ℕ} [CharP K p]
    (r : Reduction R K p)

theorem graph_lift [Field.FG K] [IsDomain R] [CharZero R] (hp : p.Prime) :
    ∃ φ : R →+* Thick R p, ∀ a, down r (φ a) = r.map a ^ p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨σ,hσ⟩ := graph_section r
  choose a ha ha' using corrected r σ hσ
  let φ : R →+* Thick R p := {
    toFun u := red p (right r (a u))
    map_one' := by
      have h := agrees r (a 1) 1 (by rw [ha,map_one]) (by rw [ha',map_one,map_one,map_one])
      rwa [map_one,map_one] at h
    map_zero' := by
      have h := agrees r (a 0) 0 (by rw [ha,map_zero]) (by rw [ha',map_zero,map_zero,map_zero])
      rwa [map_zero,map_zero] at h
    map_add' x y := by
      rw [← map_add,← map_add]
      exact agrees r _ _ (by rw [map_add,ha,ha,ha]) (by rw [map_add,ha',ha',ha',map_add,map_add])
    map_mul' x y := by
      rw [← map_mul,← map_mul]
      exact agrees r _ _ (by rw [map_mul,ha,ha,ha]) (by rw [map_mul,ha',ha',ha',map_mul,map_mul]) }
  refine ⟨φ,fun x => ?_⟩
  change down r (red p (right r (a x))) = _
  rw [down_red,pair_rel,ha]
end Jet
end MixedDerivatives
