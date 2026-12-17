module

public import MockCoefficients.TwistAffine

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Eigenforms
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
open Finset Filter UpperHalfPlane
open scoped Classical ComplexConjugate ModularForm Modular
variable {r M N : ℕ}

open Arithmetic Jet
open scoped ComplexConjugate

variable {m : ℕ} [NeZero m] {s : Weight.Newform r} {χ : DirichletCharacter ℂ m}

def CM (s : Weight.Newform r) : Prop :=
  ∃ m : ℕ, NeZero m ∧ ∃ χ : DirichletCharacter ℂ m,
    χ ^ 2 = 1 ∧ χ (-1) ≠ 1 ∧ TwistBy s s χ

omit [NeZero m] in
theorem CM.self (h : CM s) : SelfCM s := by
  obtain ⟨m,hm,χ,_,ho,ht⟩ := h
  refine ⟨m,hm,χ,?_,ht⟩
  rintro rfl
  exact ho (by simpa only [Units.val_neg,Units.val_one] using
    (MulChar.one_apply_coe (R' := ℂ) (-(1 : (ZMod m)ˣ))))

theorem TwistBy.negative_zero (h : TwistBy s s χ) (h₂ : χ^2 = 1) (ho : χ (-1) ≠ 1) :
    ∃ D : ℕ, NeZero D ∧ ∀ n : ℕ, (n : ZMod D) = -1 → s.a n = 0 := by
  have hd : ∀ᶠ p : ℕ in atTop, p.Prime → s.eps p = χ p ^ 2 * s.eps p := by
    filter_upwards [eventually_coprime (NeZero.pos m)] with p hp hp'
    rw [← MulChar.pow_apply' χ (by decide : 2 ≠ 0),h₂,char_one (hp hp'),one_mul]
  obtain ⟨D,hD,hm,he⟩ := h.indices_of_det hd
  refine ⟨D,hD,fun n hn => ?_⟩
  have hg : n.Coprime D := (ZMod.isUnit_iff_coprime ..).mp (by rw [hn]; exact isUnit_one.neg)
  have hχ : (n : ZMod m) = -1 := by
    simpa only [map_natCast,map_neg,map_one] using
      congrArg (ZMod.castHom hm (ZMod m)) hn
  have e := he n hg
  rw [hχ] at e
  exact (mul_left_eq_self₀.mp e.symm).resolve_left ho

omit [NeZero m] in
/-- The residue-one holomorphic line survives while its paired shadow
projection vanishes for an odd quadratic self-twist. -/
theorem CM.slope (h : CM s) (P : PrimitivePlane s) : P.β ∈ algs := by
  obtain ⟨m,hm,χ,h₂,ho,ht⟩ := h
  obtain ⟨D,hD,he⟩ := ht.negative_zero h₂ ho
  have hz : selectQ (wt r) (-1 : ZMod D) s.bar = 0 := by
    apply ((hasQ s.bar.form).select (wt r) (-1 : ZMod D)).ext (HasQ.zero 1)
    intro n
    split
    · change s.bar.a n = 0
      rw [s.bar_a,he n ‹_›,map_zero]
    rfl
  have hN : s.level*D^2 ∣ s.level*D^2 := dvd_rfl
  have hp := P.selected hN 1
  rw [hz,map_zero,smul_zero] at hp
  obtain ⟨hf,hf'⟩ := select_algebraic P.essential hN P.algebraic 1
  exact single_descend (pick_first s hN) (pick_algebraic s hN 1) hf hf' hp

end Eigenforms
end MockCoefficients
