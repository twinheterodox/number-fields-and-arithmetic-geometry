module

public import MockCoefficients.ShadowPrime
public import MockCoefficients.TraceFactor

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Eigenforms
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
open Finset Filter UpperHalfPlane
open scoped Classical ComplexConjugate ModularForm Modular
variable {r M N : ℕ}

open Arithmetic Jet Coordinates Arcs
variable {p d : ℕ} {s t : Weight.Newform r} {f g : ℍ → ℂ} {u : ℕ → ℂ}

variable [NeZero p]

def reduceAt (s : Weight.Newform r) (p : ℕ) [NeZero p] (f : ℍ → ℂ) :=
  selectQ 1 (0 : ZMod p) f + ((p:ℂ)^(r+1) * s.eps p) • oldAt (p^2) f

theorem reduceAt_shadow (s : Weight.Newform r) (hp : 0 < p) (G : ℂ → ℂ) :
    restrictH (traceShadow p r (traceFactor s p) G) = reduceAt s p (restrictH G) := by
  funext z
  simp only [reduceAt,selectQ_zero,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,
    slash_U,oldAt,restrictH,smul_U,smul_V (pow_pos hp 2),traceShadow,projectedShadow,
    Projection.reverseAverage,Projection.phase,zero_mul,pow_zero,one_mul,newShadow,
    ← mul_assoc,traceFactor_scale s hp]
  simp [Projection.shift]

theorem reduceAt_add (s : Weight.Newform r) (p : ℕ) [NeZero p] (f g : ℍ → ℂ) :
    reduceAt s p (f+g) = reduceAt s p f + reduceAt s p g := by
  funext z
  simp only [reduceAt,selectQ_zero,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,
    slash_U,oldAt,sum_add_distrib,mul_add]
  ring

theorem reduceAt_smul (s : Weight.Newform r) (p : ℕ) [NeZero p] (c : ℂ) (f : ℍ → ℂ) :
    reduceAt s p (c • f) = c • reduceAt s p f := by
  funext z
  simp only [reduceAt,selectQ_zero,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,
    slash_U,oldAt,← Finset.mul_sum]
  ring

theorem reduceAt_old (s t : Weight.Newform r) (hp : p.Prime)
    (hd : 0 < d) (hc : p.Coprime d) :
    reduceAt s p (oldAt d t) =
      t.a p • oldAt (d*p) t - ((p:ℂ)^(r+1) * t.eps p) • oldAt (d*p^2) t +
        ((p:ℂ)^(r+1) * s.eps p) • oldAt (d*p^2) t := by
  rw [reduceAt,selected_oldAt t hp hd hc,oldAt_twice (pow_pos hp.pos 2) hd]

theorem reduceAt_zero (s : Weight.Newform r) (hp : p.Prime) (ha : s.a p = 0)
    (hd : 0 < d) (hc : p.Coprime d) : reduceAt s p (oldAt d s) = 0 := by
  rw [reduceAt_old s s hp hd hc,ha,sub_add_cancel,zero_smul]

end Eigenforms
end MockCoefficients
