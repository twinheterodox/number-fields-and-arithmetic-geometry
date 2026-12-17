module

public import Mathlib.NumberTheory.MulChar.Lemmas
public import MockCoefficients.ResidueAffine
public import MockCoefficients.HeckeTwist

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Eigenforms
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
open Finset Filter UpperHalfPlane
open scoped Classical ComplexConjugate ModularForm Modular
variable {r M N : ℕ}

variable {m : ℕ} {s t : Weight.Newform r} {χ : DirichletCharacter ℂ m}

def TwistBy (s t : Weight.Newform r) (χ : DirichletCharacter ℂ m) : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime → t.a p = χ p * s.a p

def Twisted (s t : Weight.Newform r) : Prop :=
  ∃ m : ℕ, NeZero m ∧ ∃ χ : DirichletCharacter ℂ m, TwistBy s t χ

def SelfCM (s : Weight.Newform r) : Prop :=
  ∃ m : ℕ, NeZero m ∧ ∃ χ : DirichletCharacter ℂ m, χ ≠ 1 ∧ TwistBy s s χ

theorem raise_char (χ : DirichletCharacter ℂ m) (h : m ∣ N) {p : ℕ} (hp : p.Coprime N) :
    DirichletCharacter.changeLevel h χ p = χ p := by
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime ..).mpr hp
  rw [← hu,DirichletCharacter.changeLevel_eq_cast_of_dvd,hu,ZMod.cast_natCast h]

theorem char_unit (χ : DirichletCharacter ℂ m) {p : ℕ} (hp : p.Coprime m) :
    χ p ≠ 0 := (MulChar.apply_ne_zero_iff ..).mpr ((ZMod.isUnit_iff_coprime ..).mpr hp)

theorem char_conj (χ : DirichletCharacter ℂ m) (p : ℕ) : conj (χ p) = (χ p)⁻¹ := by
  change star _ = _
  rw [MulChar.star_apply', MulChar.inv_apply_eq_inv, Ring.inverse_eq_inv]

theorem char_one {p : ℕ} (hp : p.Coprime m) :
    (1 : DirichletCharacter ℂ m) p = 1 := by
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime ..).mpr hp
  rw [← hu,MulChar.one_apply_coe]

theorem det_at_trace {p : ℕ} (hp : p.Prime) (h₁ : p.Coprime s.level)
    (h₂ : p.Coprime t.level) (h₃ : p.Coprime m)
    (he : t.a p = χ p * s.a p) (hs : s.a p ≠ 0) :
    t.eps p = χ p ^ 2 * s.eps p := by
  have h := Weight.Theory.assemblyStep.conjugate t hp (hp.coprime_iff_not_dvd.mp h₂)
  rw [he,map_mul,char_conj,Weight.Theory.assemblyStep.conjugate s hp
    (hp.coprime_iff_not_dvd.mp h₁)] at h
  have hu := char_unit χ h₃
  have hv := char_unit s.eps h₁
  have hw := char_unit t.eps h₂
  field_simp at h
  exact h

variable [NeZero m]

/-- Conjugate prime traces determine the nebentypus wherever the trace
is nonzero. A discrepancy character elsewhere would be a self-twist. -/
theorem TwistBy.determinants (h : TwistBy s t χ) (hs : ¬SelfCM s) :
    ∀ᶠ p : ℕ in atTop, p.Prime → t.eps p = χ p ^ 2 * s.eps p := by
  let L := m * s.level * t.level
  have hl : 0 < L := Nat.mul_pos (Nat.mul_pos (NeZero.pos m) s.positive) t.positive
  have hm : m ∣ L := (dvd_mul_right ..).trans (dvd_mul_right ..)
  have hv : s.level ∣ L := (dvd_mul_left ..).trans (dvd_mul_right ..)
  have hw : t.level ∣ L := dvd_mul_left ..
  let δ : DirichletCharacter ℂ L := DirichletCharacter.changeLevel hw t.eps *
    (DirichletCharacter.changeLevel hm χ ^ 2 * DirichletCharacter.changeLevel hv s.eps)⁻¹
  have ha (p : ℕ) (hc : p.Coprime L) :
      δ p = t.eps p * (χ p ^ 2 * s.eps p)⁻¹ := by
    unfold δ
    rw [MulChar.mul_apply,MulChar.inv_apply_eq_inv',
      MulChar.mul_apply,MulChar.pow_apply' _ (by decide : 2 ≠ 0),
      raise_char _ hw hc,raise_char _ hm hc,raise_char _ hv hc]
  have he : δ = 1 := by
    by_contra hne
    refine hs ⟨L,⟨hl.ne'⟩,δ,hne,?_⟩
    filter_upwards [h,eventually_coprime hl] with p ht hc hp
    by_cases hz : s.a p = 0
    · rw [hz,mul_zero]
    have hh := hc hp
    have e := det_at_trace hp (hh.of_dvd_right hv) (hh.of_dvd_right hw)
      (hh.of_dvd_right hm) (ht hp) hz
    rw [ha p hh,← e,mul_inv_cancel₀ (char_unit _ (hh.of_dvd_right hw)),one_mul]
  filter_upwards [eventually_coprime hl] with p hc hp
  have hh := hc hp
  have eq := ha p hh
  rw [he,char_one hh] at eq
  exact (mul_inv_eq_one₀ (mul_ne_zero (pow_ne_zero 2 (char_unit χ (hh.of_dvd_right hm)))
    (char_unit s.eps (hh.of_dvd_right hv)))).mp eq.symm

end Eigenforms
end MockCoefficients
