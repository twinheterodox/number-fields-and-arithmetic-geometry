module

public import MockCoefficients.CMSlope
public import MockCoefficients.CMLimit

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Eigenforms
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
open Finset Filter UpperHalfPlane
open scoped Classical ComplexConjugate ModularForm Modular
variable {r M N : ℕ}

open Arithmetic Jet Coordinates
variable {p d : ℕ} {s t : Weight.Newform r} {f g : ℍ → ℂ} {u : ℕ → ℂ}

def oldAt (d : ℕ) (f : ℍ → ℂ) (z : ℍ) := f (toReal (Vmat d) • z)

def stepCoeff (d : ℕ) (u : ℕ → ℂ) (n : ℕ) := if d ∣ n then u (n/d) else 0

theorem oldAt_series (h : HasQ 1 f u) (hd : 0 < d) :
    HasQ 1 (oldAt d f) (stepCoeff d u) := by
  intro z
  simpa only [slash_V hd,sub_self,zpow_zero,mul_one,one_mul,oldAt,stepCoeff]
    using h.slash_Vmat 1 hd z

theorem oldAt_twice (hp : 0 < p) (hd : 0 < d) (f : ℍ → ℂ) :
    oldAt p (oldAt d f) = oldAt (d*p) f := by
  funext z
  refine congrArg f (UpperHalfPlane.ext ?_)
  rw [smul_V hd,smul_V hp,smul_V (mul_pos hd hp),Nat.cast_mul,mul_assoc]

theorem oldAt_prime (s : Weight.Newform r) (hp : p.Prime) (hd : p.Coprime d) (n : ℕ) :
    s.a p * stepCoeff d s.a n = stepCoeff d s.a (p*n) +
      (p:ℂ)^(r+1) * s.eps p * stepCoeff p (stepCoeff d s.a) n := by
  unfold stepCoeff
  simp only [hd.symm.dvd_mul_left]
  by_cases h : d ∣ n
  · rw [ite_eq_left h,ite_eq_left h,Nat.mul_div_assoc _ h,s.prime_coeff hp]
    by_cases h' : p ∣ n
    · have h₁ := hd.dvd_mul_left (n := n/d)
      have h₂ := hd.symm.dvd_mul_left (n := n/p)
      rw [Nat.mul_div_cancel' h] at h₁
      rw [Nat.mul_div_cancel' h'] at h₂
      rw [ite_eq_left (h₁.mp h'),ite_eq_left h',ite_eq_left (h₂.mp h),Nat.div_right_comm]
    have hn : ¬p ∣ n/d := fun he => h' (he.trans (Nat.div_dvd_of_dvd h))
    rw [ite_eq_right h',ite_eq_right hn]
  rw [ite_eq_right h,ite_eq_right h]
  by_cases h' : p ∣ n
  · rw [ite_eq_left h',ite_eq_right (show ¬d ∣ n/p from fun he => h (he.trans (Nat.div_dvd_of_dvd h')))]
    ring
  rw [ite_eq_right h']
  ring

variable [NeZero p]

theorem selected_oldAt (s : Weight.Newform r) (hp : p.Prime)
    (hd : 0 < d) (hc : p.Coprime d) :
    selectQ 1 (0 : ZMod p) (oldAt d s) =
      s.a p • oldAt (d*p) s - ((p:ℂ)^(r+1) * s.eps p) • oldAt (d*p^2) s := by
  rw [← oldAt_twice hp.pos hd,← oldAt_twice (pow_pos hp.pos 2) hd,
    pow_two,← oldAt_twice hp.pos hp.pos]
  have h : HasQ 1 (oldAt d s) (stepCoeff d s.a) := oldAt_series (hasQ s.form) hd
  have h₁ := oldAt_series h hp.pos
  apply (h.select 1 (0 : ZMod p)).ext
    ((h₁.smul _).sub ((oldAt_series h₁ hp.pos).smul _))
  intro n
  simp only [ZMod.natCast_eq_zero_iff]
  by_cases he : p ∣ n
  · obtain ⟨n,rfl⟩ := he
    simp only [stepCoeff,ite_eq_left (dvd_mul_right p n),Nat.mul_div_cancel_left _ hp.pos]
    exact (eq_sub_iff_add_eq.mpr (oldAt_prime s hp hc n).symm)
  simp [stepCoeff,he]

end Eigenforms
end MockCoefficients
