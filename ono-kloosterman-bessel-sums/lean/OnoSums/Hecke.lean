module

public import OnoSums.Translate

@[expose] public section
noncomputable section
namespace OnoSums
open ZMod

variable {s : ℕ} [NeZero s]

def invariant (w : ZMod s → ℂ) : Prop :=
  ∀ (u : (ZMod s)ˣ) j, w ((u^2).val * j) = w j

theorem translate_invariant {χ : ZMod s → ℂ} (hχ : invariant χ) :
    invariant (twistWeights χ) := by
  intro u
  have h : (fun j => twistWeights χ ((u^2).val * j)) = twistWeights χ := by
    apply dft.injective
    funext k
    rw [dft_comp_unitMul,twistWeights,LinearEquiv.apply_symm_apply,← inv_pow,← mul_neg]
    exact hχ u⁻¹ (-k)
  exact congrFun h

def fourierTwist (w : ZMod s → ℂ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  (∑ j, w j * stdAddChar (j*(n:ZMod s))) * f n

def eigensystem (good : ℕ → Prop) (c eigenval f : ℕ → ℂ) : Prop :=
  ∀ p, good p → ∀ n : ℕ, 0 < n → f (p*n) + (if p ∣ n then c p * f (n/p) else 0) = eigenval p * f n

structure TwistSystem (s : ℕ) [NeZero s] (e : A) where
  χ : ZMod s → ℂ
  alg : ∀ a, χ a ∈ A
  evenOdd : ∀ a, χ (-a) = (e:ℂ) * χ a
  mult : ∀ m n : ZMod s, χ (m*n) = χ m * χ n
  unital : χ 1 = 1
  quadratic : invariant χ
  good : ℕ → Prop
  away : ∀ p, good p → χ p ^ 2 = 1
  c : ℕ → ℂ
  eigenval : ℕ → ℂ
  f : ℕ → ℂ
  normalized : f 1 = 1
  eigen : eigensystem good c eigenval f

namespace TwistSystem
variable {e : A} (d : TwistSystem s e)

theorem coefficients (n : ℕ) : fourierTwist (twistWeights d.χ) d.f n = d.χ n * d.f n := by
  rw [fourierTwist,translate_fourier]

theorem first : fourierTwist (twistWeights d.χ) d.f 1 = 1 := by
  rw [d.coefficients,Nat.cast_one,d.unital,d.normalized,mul_one]

theorem twisted :
    eigensystem d.good d.c (fun p => d.χ p * d.eigenval p)
      (fourierTwist (twistWeights d.χ) d.f) := by
  intro p hp n hn
  have h : p ∣ n → d.χ (n/p : ℕ) = d.χ p * d.χ n := by
    intro h
    calc
      _ = d.χ p ^ 2 * d.χ (n/p : ℕ) := by rw [d.away _ hp,one_mul]
      _ = d.χ p * d.χ n := by
        rw [sq,mul_assoc,← d.mult,← Nat.cast_mul,Nat.mul_div_cancel' h]
  have he := d.eigen p hp n hn
  simp only [d.coefficients,Nat.cast_mul,d.mult]
  split_ifs at he ⊢ with hd
  · rw [h hd]
    linear_combination d.χ p * d.χ n * he
  · linear_combination d.χ p * d.χ n * he

end TwistSystem
end OnoSums
