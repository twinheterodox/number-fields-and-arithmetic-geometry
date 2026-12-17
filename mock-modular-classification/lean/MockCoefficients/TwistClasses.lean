module

public import MockCoefficients.CMSlope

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
variable {s t u : Weight.Newform r}

theorem Twisted.refl (s : Weight.Newform r) : Twisted s s := by
  refine ⟨1,inferInstance,1,?_⟩
  filter_upwards with p _
  rw [char_one (Nat.coprime_one_right p),one_mul]

theorem Twisted.symm (h : Twisted s t) : Twisted t s := by
  obtain ⟨m,hm,χ,ht⟩ := h
  refine ⟨m,hm,χ⁻¹,?_⟩
  filter_upwards [ht,eventually_coprime (NeZero.pos m)] with p he hc hp
  rw [he hp,MulChar.inv_apply_eq_inv',inv_mul_cancel_left₀ (char_unit _ (hc hp))]

theorem Twisted.trans (h : Twisted s t) (j : Twisted t u) : Twisted s u := by
  obtain ⟨m,hm,χ,ht⟩ := h
  obtain ⟨n,hn,ψ,hu⟩ := j
  have hd : m ∣ m*n := dvd_mul_right ..
  have he : n ∣ m*n := dvd_mul_left ..
  refine ⟨m*n,inferInstance,DirichletCharacter.changeLevel he ψ *
    DirichletCharacter.changeLevel hd χ,?_⟩
  filter_upwards [ht,hu,eventually_coprime (NeZero.pos (m*n))] with p hs ht hc hp
  rw [ht hp,hs hp,MulChar.mul_apply,raise_char _ he (hc hp),raise_char _ hd (hc hp),mul_assoc]

theorem twist_bar (s : Weight.Newform r) : Twisted s s.bar := by
  refine ⟨s.level,inferInstance,s.eps⁻¹,?_⟩
  filter_upwards [eventually_coprime s.positive] with p hc hp
  rw [s.bar_a,Weight.Theory.assemblyStep.conjugate s hp
    (hp.coprime_iff_not_dvd.mp (hc hp)),MulChar.inv_apply_eq_inv']

theorem twist_bar_iff : Twisted s.bar t.bar ↔ Twisted s t :=
  ⟨fun h => (twist_bar s).trans (h.trans (twist_bar t).symm),
    fun h => (twist_bar s).symm.trans (h.trans (twist_bar t))⟩

theorem Twisted.transport (h : Twisted s t) {m : ℕ} {χ : DirichletCharacter ℂ m}
    (hs : TwistBy s s χ) : TwistBy t t χ := by
  obtain ⟨n,hn,ψ,ht⟩ := h
  filter_upwards [ht,hs] with p he ha hp
  rw [he hp, mul_left_comm (χ _) (ψ _),← ha hp]

theorem Twisted.cm (h : Twisted s t) (hs : CM s) : CM t := by
  obtain ⟨m,hm,χ,h₂,ho,ht⟩ := hs
  exact ⟨m,hm,χ,h₂,ho,h.transport ht⟩

theorem Twisted.cm_iff (h : Twisted s t) : CM s ↔ CM t := ⟨h.cm,h.symm.cm⟩

theorem Twisted.self (h : Twisted s t) (hs : SelfCM s) : SelfCM t := by
  obtain ⟨m,hm,χ,hχ,ht⟩ := hs
  exact ⟨m,hm,χ,hχ,h.transport ht⟩

theorem Twisted.self_iff (h : Twisted s t) : SelfCM s ↔ SelfCM t := ⟨h.self,h.symm.self⟩

end Eigenforms
end MockCoefficients
