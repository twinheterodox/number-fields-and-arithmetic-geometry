module

public import MockCoefficients.TwistDeterminant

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
variable {m : ℕ} [NeZero m] {s t : Weight.Newform r} {χ : DirichletCharacter ℂ m}

def natCharacter (χ : DirichletCharacter ℂ m) : ℕ →* ℂ where
  toFun n := χ n
  map_one' := by simp
  map_mul' := by intros; simp

/-- Uniform comparison including all prime powers at good primes. -/
theorem TwistBy.indices_of_det (h : TwistBy s t χ)
    (hdet : ∀ᶠ p : ℕ in atTop, p.Prime → t.eps p = χ p ^ 2 * s.eps p) :
    ∃ D : ℕ, NeZero D ∧ m ∣ D ∧ ∀ n : ℕ, n.Coprime D → t.a n = χ n * s.a n := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp ((show ∀ᶠ p : ℕ in atTop,
    p.Prime → t.a p = χ p * s.a p from h).and hdet)
  let D := m*b.factorial
  have hD : 0 < D := Nat.mul_pos (NeZero.pos m) (Nat.factorial_pos b)
  refine ⟨D,⟨hD.ne'⟩,dvd_mul_right ..,fun n hn => ?_⟩
  obtain rfl|hn' := Nat.eq_zero_or_pos n
  · rw [t.a_zero,s.a_zero,mul_zero]
  refine Density.twist_of_primes (S := D.primeFactors) (χ := natCharacter χ)
    (X := neb r t.eps) (Y := neb r s.eps) (multiplicative t) (multiplicative s) ?_ _ hn' ?_
  · intro p hp he
    have hle : b ≤ p := by
      by_contra! hlt
      exact he ((Nat.mem_primeFactors_of_ne_zero hD.ne').mpr
        ⟨hp,dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos hlt.le) m⟩)
    obtain ⟨ha,hc⟩ := hb p hle
    refine ⟨t.ppow hp,s.ppow hp,ha hp,?_⟩
    change (p:ℂ)^(r+1) * t.eps p = χ p ^ 2 * ((p:ℂ)^(r+1)*s.eps p)
    rw [hc hp]
    ring
  intro p hp
  exact (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
    (hn.symm.of_dvd_left (Nat.dvd_of_mem_primeFactors hp))

theorem TwistBy.good_indices (h : TwistBy s t χ) (hs : ¬SelfCM s) :
    ∃ D : ℕ, NeZero D ∧ m ∣ D ∧ ∀ n : ℕ, n.Coprime D → t.a n = χ n * s.a n :=
  h.indices_of_det (h.determinants hs)

/-- Affine dependence of primitive slopes, with a nonzero multiplier,
using only the prime-trace definition of twisting. -/
theorem TwistBy.affine (h : TwistBy s t χ) (hs : ¬SelfCM s)
    (P : PrimitivePlane s) (Q : PrimitivePlane t) :
    ∃ A B : ℂ, A ∈ algs ∧ B ∈ algs ∧ B ≠ 0 ∧ P.β = A + B*Q.β := by
  obtain ⟨D,hD,hd,he⟩ := h.good_indices hs
  let N := (s.level*D^2)*(t.level*D^2)
  have : NeZero N := by unfold N; infer_instance
  have hc : χ (-1) ≠ 0 := (MulChar.apply_ne_zero_iff ..).mpr isUnit_one.neg
  refine affine_by_residue (N := N) (m := D) P Q (dvd_mul_right ..) (dvd_mul_left ..)
    (fun n hn => ?_) hc (fun n hn => ?_)
  · have hg : n.Coprime D := (ZMod.isUnit_iff_coprime ..).mp (by rw [hn]; exact isUnit_one)
    have hm : (n : ZMod m) = 1 := by simpa only [map_natCast,map_one] using congrArg (ZMod.castHom hd (ZMod m)) hn
    rw [he n hg,hm,map_one,one_mul]
  have hg : n.Coprime D := (ZMod.isUnit_iff_coprime ..).mp (by rw [hn]; exact isUnit_one.neg)
  have hm : (n : ZMod m) = -1 := by simpa only [map_natCast,map_neg,map_one] using congrArg (ZMod.castHom hd (ZMod m)) hn
  rw [he n hg,hm]

omit [NeZero m] in
theorem Twisted.affine (h : Twisted s t) (hs : ¬SelfCM s)
    (P : PrimitivePlane s) (Q : PrimitivePlane t) :
    ∃ A B : ℂ, A ∈ algs ∧ B ∈ algs ∧ B ≠ 0 ∧ P.β = A + B*Q.β := by
  obtain ⟨d,hd,ξ,hξ⟩ := h
  exact hξ.affine hs P Q

end Eigenforms
end MockCoefficients
