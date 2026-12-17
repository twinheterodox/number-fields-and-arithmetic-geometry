module

public import MockCoefficients.ShiftWeak

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Arithmetic

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open UpperHalfPlane ModularForm CongruenceSubgroup MatrixGroups LaurentSeries
open scoped Classical ModularForm Modular Manifold
open Arcs
variable {N : ℕ} [NeZero N] {k : ℤ} {f g : ℍ → ℂ}

open Jet Coordinates
open scoped ComplexConjugate
variable {L m r : ℕ}

theorem antiAt_add (L r : ℕ) (f g : ℍ → ℂ) :
    antiClass (Gamma1 L) r ((f+g) ∘ ofComplex) =
      antiClass (Gamma1 L) r (f ∘ ofComplex) + antiClass (Gamma1 L) r (g ∘ ofComplex) := by
  simp only [antiClass,← map_add]
  congr 1
  funext x z v
  simp [antiDifferential,add_mul]

def antiAt (L r : ℕ) : (ℍ → ℂ) →ₛₗ[starRingEnd ℂ] Coh L r where
  toFun g := antiClass (Gamma1 L) r (g ∘ ofComplex)
  map_add' := antiAt_add L r
  map_smul' c g := antiClass_smul (Gamma1 L) r (g ∘ ofComplex) c

omit [NeZero N] in
theorem shift_hol (h : 0 < m) (t : ℤ) (hn : L*m^2 ∣ N) (r : ℕ) (f : ℍ → ℂ) :
    shiftClass h t hn r (classAt (Gamma1 L) r f) =
      classAt (Gamma1 N) r (f ∣[Modular.Weight.wt r] Modular.Umat ((t:ℚ)/m)) := by
  let a := (t:ℚ)/m
  rw [shift_move,← shift_restrict,classAt_restrict]
  change (exactForms (Gamma1 N) r).mkQ (shiftForm a (holDifferential r (f ∘ ofComplex))) =
    (exactForms (Gamma1 N) r).mkQ (holDifferential r (fun z => (f ∘ ofComplex) (z+a)))
  congr 1
  funext x z v
  simp [shiftForm,holDifferential]

omit [NeZero N] in
theorem shift_anti (h : 0 < m) (t : ℤ) (hn : L*m^2 ∣ N) (r : ℕ) (g : ℍ → ℂ) :
    shiftClass h t hn r (antiAt L r g) =
      antiAt N r (g ∣[Modular.Weight.wt r] Modular.Umat ((t:ℚ)/m)) := by
  let a := (t:ℚ)/m
  rw [shift_move]
  refine Eq.trans ?_ (antiClass_congr (Gamma1 N) r
    ((shift_restrict a g).trans (extension_restrict _).symm))
  change (exactForms (Gamma1 N) r).mkQ (shiftForm a (antiDifferential r (g ∘ ofComplex))) =
    (exactForms (Gamma1 N) r).mkQ (antiDifferential r (fun z => (g ∘ ofComplex) (z+a)))
  congr 1
  funext x z v
  simp [shiftForm,antiDifferential]

variable [NeZero m]

def selectClass (hn : L*m^2 ∣ N) (r : ℕ) (u : ZMod m) : Coh L r →ₗ[ℂ] Coh N r :=
  (m:ℂ)⁻¹ • ∑ b : ZMod m, ZMod.stdAddChar (-(u*b)) • shiftClass (NeZero.pos m) b.val hn r

omit [NeZero N] in
theorem select_hol (hn : L*m^2 ∣ N) (r : ℕ) (u : ZMod m) (f : ℍ → ℂ) :
    selectClass hn r u (classAt (Gamma1 L) r f) =
      classAt (Gamma1 N) r (Modular.selectQ (Modular.Weight.wt r) u f) := by
  rw [selectClass,Modular.selectQ,map_smul,map_sum,LinearMap.smul_apply,LinearMap.sum_apply]
  simp only [LinearMap.smul_apply,shift_hol,Int.cast_natCast,map_smul]

theorem conj_std (a : ZMod m) : conj (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  rw [← ZMod.natCast_zmod_val a,← Int.cast_natCast,← Int.cast_neg]
  rw [ZMod.stdAddChar_coe,ZMod.stdAddChar_coe,← Complex.exp_conj]
  simp only [map_div₀,map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I,map_intCast,map_natCast,
    Int.cast_neg,mul_neg,neg_mul]

omit [NeZero N] in
theorem select_anti (hn : L*m^2 ∣ N) (r : ℕ) (u : ZMod m) (g : ℍ → ℂ) :
    selectClass hn r u (antiAt L r g) =
      antiAt N r (Modular.selectQ (Modular.Weight.wt r) (-u) g) := by
  rw [selectClass,Modular.selectQ,map_smulₛₗ,map_sum,LinearMap.smul_apply,LinearMap.sum_apply]
  simp only [LinearMap.smul_apply,shift_anti,Int.cast_natCast,map_smulₛₗ,
    map_inv₀,map_natCast,conj_std,neg_mul,neg_neg]
end Arithmetic
end MockCoefficients
