module

public import MixedDerivatives.Model

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset

open Jet
open scoped IsMulCommutative
variable {R K : Type} [CommRing R] [Field K] {p N l g : ℕ}
    {r : Reduction R K p} {x z : Fin g → R} {s : ℕ → ℕ} {F : Fields R}

variable [CharP K p]

theorem Shape.back_unit (h : Shape p N l s) (K : Type) [Field K] [CharP K p] :
    (back p N l s : K) ≠ 0 := by
  let : Fact p.Prime := ⟨h.prime⟩
  rw [back_cast]
  exact (map_ne_zero_iff _ (RingHom.injective _)).mpr (return_unit h.prime h.odd h.large
    (h.positive 0 (by omega)) (h.hol 0 (by omega)) h.pole h.bound h.close
    (h.positive l (by omega)) (h.hol l le_rfl) (h.next l le_rfl))

theorem Model.smooth (m : Model N l r x z s F) : Smooth p (F.field l) := by
  refine ⟨m.prime,m.odd,m.localUnits,fun a => ?_⟩
  rw [← r.kernel,← r.iterate_map,← iterDer_apply m.prime]
  have ht : iterDer m.prime (r.reduce (F.field l)) = 0 := m.tower.end_zero
  rw [ht]; rfl

variable [IsDomain R] [CharZero R]

theorem Model.short_rule (m : Model N l r x z s F) : Short p l F.op (weights p N s) := by
  let : Fact p.Prime := ⟨m.prime⟩
  intro i hi
  suffices ∃ w : F.ops, F.op i ^ p - (weights p N s i : F.ops) * F.op (i+1) = p * w by
    obtain ⟨w,hw⟩ := this
    exact ⟨w,sub_eq_iff_eq_add'.mp hw⟩
  apply F.saturated _ m.prime.ne_zero
  intro a
  rw [map_sub,F.act_nat,F.act_pow,F.act_op,← r.kernel,map_sub,map_mul,map_natCast,
    weights_cast K p N s,← r.iterate_map,← iterDer_apply m.prime]
  have ht : iterDer m.prime (r.reduce (F.field i)) =
      hwt K p N s i • r.reduce (F.field (i+1)) := m.tower.link hi
  rw [ht,smul_apply,smul_eq_mul,r.reduce_map,sub_self]

theorem Model.last_rule (m : Model N l r x z s F) : (p:F.ops) ∣ F.op l ^ p :=
  F.saturated _ m.prime.ne_zero (fun a => by rw [F.act_pow]; exact m.smooth.step a)

theorem Model.long_rule [Field.FG K] (m : Model N l r x z s F) :
    Long p l F.op (back p N l s) := by
  let : Fact p.Prime := ⟨m.prime⟩
  let d := m.smooth
  have ht := d.returned r m.curve (m.basis l le_rfl) m.tower.toChart
    (r.reduce (F.field 0)) (m.tower.basis 0 (by omega)) m.large
    (m.positive 0 (by omega)) (m.hol 0 (by omega)) m.pole m.bound m.close
    (m.positive _ (by omega)) (m.hol l le_rfl) (m.next l le_rfl)
  obtain ⟨A,hA⟩ := F.saturated (F.op l ^ (p^2)) (pow_ne_zero p m.prime.ne_zero)
    (fun a => by rw [Nat.cast_pow,F.act_pow,d.eq_top]; exact dvd_mul_right ..)
  have htop (a : R) : F.act a A = d.top a := by
    apply mul_left_cancel₀ (pow_ne_zero p (Nat.cast_ne_zero.mpr m.prime.ne_zero : (p:R) ≠ 0))
    rw [← d.eq_top,← F.act_pow,hA,F.act_nat,Nat.cast_pow]
  have hdiv (a : R) : (p:R) ∣ F.act a (A - (back p N l s : F.ops)*F.op 0) := by
    rw [map_sub,F.act_nat,F.act_op,htop,← r.kernel,map_sub,map_mul,map_natCast,
      ← d.action_map,ht,smul_apply,smul_eq_mul,r.reduce_map,back_cast K p N l s,sub_self]
  obtain ⟨V,hV⟩ := F.saturated _ m.prime.ne_zero hdiv
  exact ⟨V,by rw [hA,Nat.cast_pow,← sub_eq_iff_eq_add'.mp hV]⟩
end MixedDerivatives
