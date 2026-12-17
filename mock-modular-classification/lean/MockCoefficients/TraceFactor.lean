module

public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import MockCoefficients.CMSlope
public import Mathlib.NumberTheory.DirichletCharacter.Bounds

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Eigenforms
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
open Finset Filter UpperHalfPlane
open scoped Classical ComplexConjugate ModularForm Modular
variable {r M N : ℕ}

open Arithmetic
variable {p d : ℕ} {s t : Weight.Newform r} {f g : ℍ → ℂ} {u : ℕ → ℂ}

def traceFactor (s : Weight.Newform r) (p : ℕ) : ℂ :=
  conj (s.eps p) / (p:ℂ)^(r+1)

theorem traceFactor_scale (s : Weight.Newform r) (hp : 0 < p) :
    conj (traceFactor s p) * ((p^2:ℕ):ℂ)^(r+1) = (p:ℂ)^(r+1) * s.eps p := by
  have h : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [traceFactor,map_div₀,starRingEnd_self_apply,map_pow,map_natCast (starRingEnd ℂ),Nat.cast_pow,
    pow_right_comm,sq]
  field_simp

theorem traceFactor_alg (s : Weight.Newform r) (h : p.Coprime s.level) :
    traceFactor s p ∈ algs := by
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime ..).mpr h
  have he : IsAlgebraic ℚ (s.eps p) := by
    rw [← hu]
    apply IsAlgebraic.of_pow (n := Nat.card (ZMod s.level)ˣ) Nat.card_pos
    rw [← map_pow,← Units.val_pow_eq_pow_val,pow_card_eq_one',Units.val_one,map_one]
    exact isAlgebraic_one
  rw [traceFactor,s.eps_conj]
  exact mem_algebraicClosure_iff.mpr (by rw [div_eq_mul_inv]; exact he.inv.mul ((isAlgebraic_natCast ..).pow _).inv)

theorem traceFactor_ne (s : Weight.Newform r) (hp : p.Prime) (h : p.Coprime s.level) :
    1 + traceFactor s p ≠ 0 := by
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime ..).mpr h
  have hn : ‖s.eps p‖ = 1 := by rw [← hu]; exact s.eps.unit_norm_eq_one u
  intro he
  have he' := congrArg norm (eq_neg_of_add_eq_zero_right he)
  rw [traceFactor,norm_div,Complex.norm_conj,hn,norm_pow,Complex.norm_natCast,
    norm_neg,norm_one,one_div,inv_eq_one] at he'
  exact (one_lt_pow₀ (show 1 < (p:ℝ) by exact_mod_cast hp.one_lt)
    (Nat.succ_ne_zero r)).ne he'.symm

theorem CM.trace_zero (hs : CM s) (b : ℕ) :
    ∃ p : ℕ, b < p ∧ p.Prime ∧ p.Coprime s.level ∧ s.a p = 0 := by
  obtain ⟨m,hm,χ,h₂,ho,ht⟩ := hs
  obtain ⟨D,hD,he⟩ := ht.negative_zero h₂ ho
  obtain ⟨p,hp,hq,hr⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    (show IsUnit (-1 : ZMod D) from isUnit_one.neg) (max b s.level)
  exact ⟨p,(le_max_left ..).trans_lt hp,hq,hq.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt s.positive ((le_max_right ..).trans_lt hp)),he p hr⟩

end Eigenforms
end MockCoefficients
