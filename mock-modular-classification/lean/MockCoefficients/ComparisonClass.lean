module

public import MockCoefficients.ClassObstruction

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Jet
open Complex Projection Filter Function
open scoped ComplexConjugate Topology ContDiff Classical

open UpperHalfPlane hiding I
open Arcs Coordinates Finset
open scoped Modular ModularForm

variable {M r q w d : ℕ} {F G : ℂ → ℂ} {z : ℂ}

variable {Γ : Subgroup Change}

/-- The unscaled comparison differential in the affine polynomial trivialization. -/
def holDifferential (r : ℕ) (H : ℂ → ℂ) (X z v : ℂ) :=
  H z * (X-z)^r * v

def antiDifferential (r : ℕ) (G : ℂ → ℂ) (X z v : ℂ) :=
  conj (G z) * (X-conj z)^r * conj v

def holClass (Γ : Subgroup Change) (r : ℕ) : (ℂ → ℂ) →ₗ[ℂ] DifferentialClass Γ r where
  toFun H := (exactForms Γ r).mkQ (holDifferential r H)
  map_add' H K := by
    rw [← map_add]
    congr 1
    funext x z v
    simp [holDifferential,add_mul]
  map_smul' a H := by
    change _ = a • (exactForms Γ r).mkQ (holDifferential r H)
    rw [← map_smul]
    congr 1
    funext x z v
    simp [holDifferential,mul_assoc]

def antiClass (Γ : Subgroup Change) (r : ℕ) (G : ℂ → ℂ) :=
  (exactForms Γ r).mkQ (antiDifferential r G)

def bolScale (r : ℕ) := scale^(r+1) / r.factorial

theorem bolScale_ne (r : ℕ) : bolScale r ≠ 0 :=
  div_ne_zero (pow_ne_zero _ scale_ne) (by exact_mod_cast r.factorial_ne_zero)

theorem amp_ne (r : ℕ) : amp r ≠ 0 := by
  unfold amp
  have h := I_ne_zero
  exact div_ne_zero (div_ne_zero h (by norm_num)) (pow_ne_zero _ (mul_ne_zero (by norm_num) h))

theorem bolForm_class (Γ : Subgroup Change) (r : ℕ) (H : ℂ → ℂ) :
    (exactForms Γ r).mkQ (bolForm r H) = bolScale r • holClass Γ r H := by
  change _ = bolScale r • (exactForms Γ r).mkQ (holDifferential r H)
  rw [← map_smul]
  congr 1
  funext x z v
  simp [bolForm,bolScale,holDifferential,mul_assoc]

theorem antiForm_class (Γ : Subgroup Change) (r : ℕ) (G : ℂ → ℂ) :
    (exactForms Γ r).mkQ (antiForm r G) = amp r • antiClass Γ r G := by
  rw [antiClass,← map_smul]
  congr 1
  funext x z v
  simp only [antiForm,amp,antiDifferential,Pi.smul_apply,smul_eq_mul]
  ring

theorem WithShadow.comparison (h : WithShadow r F G)
    (hi : ∀ γ ∈ Γ, restrictH F ∣[-(r:ℤ)] γ = restrictH F) :
    holClass Γ r (bol r F) = (-amp r / bolScale r) • antiClass Γ r G := by
  have he := h.class_relation hi
  rw [bolForm_class,antiForm_class] at he
  rw [div_eq_inv_mul,mul_smul, _root_.neg_smul (amp r) (antiClass Γ r G),← he,inv_smul_smul₀ (bolScale_ne r)]

theorem Maass.holClass_iff (h : Maass M r F G)
    (hle : CongruenceSubgroup.Gamma M ≤ Γ)
    (hi : ∀ γ ∈ Γ, restrictH F ∣[-(r:ℤ)] γ = restrictH F) :
    holClass Γ r (bol r F) = 0 ↔ restrictH G = 0 := by
  rw [← h.class_zero_iff hle hi,bolForm_class,smul_eq_zero,or_iff_right (bolScale_ne r)]

theorem Maass.antiClass_iff (h : Maass M r F G)
    (hle : CongruenceSubgroup.Gamma M ≤ Γ)
    (hi : ∀ γ ∈ Γ, restrictH F ∣[-(r:ℤ)] γ = restrictH F) :
    antiClass Γ r G = 0 ↔ restrictH G = 0 := by
  rw [← h.anti_zero_iff hle hi,antiForm_class,smul_eq_zero,or_iff_right (amp_ne r)]

end Jet
end MockCoefficients
