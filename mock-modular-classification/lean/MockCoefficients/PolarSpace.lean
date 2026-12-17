module

public import MockCoefficients.MoveCusp

@[expose] public section
noncomputable section
namespace MockCoefficients
open Function


namespace Coordinates
open Complex Arcs
open UpperHalfPlane hiding I
open scoped Matrix MatrixGroups Modular ModularForm Classical

open Filter

theorem move_tendsto {a : ℚ} (ha : 0 < a) (b : ℚ) :
    Tendsto (move ha b) atImInfty atImInfty := by
  have he : UpperHalfPlane.im ∘ move ha b = fun z : ℍ => (a:ℝ) * z.im := by
    funext z
    change (affine a b z).im = _
    simp [affine]
  rw [atImInfty,tendsto_comap_iff,he]
  exact tendsto_comap.const_mul_atTop (by exact_mod_cast ha)

def exponential (r : ℚ) (z : ℍ) := Complex.exp (-2 * Real.pi * I * r * (z:ℂ))

theorem exponential_move {a : ℚ} (ha : 0 < a) (b r : ℚ) (z : ℍ) :
    exponential r (move ha b z) = rot (-r*b) * exponential (r*a) z := by
  rw [exponential,exponential,rot,← Complex.exp_add]
  congr 1
  change -2 * (Real.pi:ℂ) * I * r * affine a b z = _
  unfold affine
  push_cast
  ring

/-- Algebraic polar data, modulo bounded functions. Constants are unrestricted.
Finite sums allow different cusp widths within the same principal part. -/
inductive Over (K : IntermediateField ℚ ℂ) : (ℍ → ℂ) → Prop
| bounded {f} : IsBoundedAtImInfty f → Over K f
| term {r : ℚ} : 0 < r → Over K (exponential r)
| add {f g} : Over K f → Over K g → Over K (f+g)
| smul {c : ℂ} {f} : c ∈ K → Over K f → Over K (c • f)

variable {K : IntermediateField ℚ ℂ} {F : ℍ → ℂ}

theorem Over.change (h : Over K F) (hK : algebraicClosure ℚ ℂ ≤ K)
    {a : ℚ} (ha : 0 < a) (b : ℚ) : Over K (F ∘ move ha b) := by
  induction h with
  | bounded h => exact .bounded (Asymptotics.IsBigO.comp_tendsto h (move_tendsto ha b))
  | @term r hr =>
    rw [show exponential r ∘ move ha b = rot (-r*b) • exponential (r*a) from
      funext (exponential_move ha b r)]
    exact .smul (hK (mem_algebraicClosure_iff.mpr (algebraic_rot _))) (.term (mul_pos hr ha))
  | add _ _ h₁ h₂ => exact .add h₁ h₂
  | smul h _ ih => exact .smul h ih

def Polar (K : IntermediateField ℚ ℂ) (k : ℤ) (F : ℍ → ℂ) :=
  ∀ s : Change, Over K (F ∣[k] s)

theorem Polar.change {k : ℤ} (h : Polar K k F) (hK : algebraicClosure ℚ ℂ ≤ K)
    {a : ℚ} (ha : 0 < a) (b : ℚ) : Polar K k (F ∘ move ha b) := by
  intro s
  obtain ⟨g,u,v,t,hu,_,he⟩ := slash_affine k s ha b
  rw [show ((F ∘ move ha b) ∣[k] s) = (t:ℂ) ^ (-k) • ((F ∣[k] g⁻¹) ∘ move hu v)
    from funext (he F)]
  exact .smul (by rw [← Rat.cast_zpow]; exact hK (mem_algebraicClosure_iff.mpr (isAlgebraic_ratCast ℚ _))) ((h g⁻¹).change hK hu v)

end Coordinates


namespace Coordinates
open Complex Arcs
open UpperHalfPlane hiding I
open scoped Matrix MatrixGroups Modular ModularForm Classical

variable {K : IntermediateField ℚ ℂ} {F : ℍ → ℂ} {k : ℤ}

theorem polar_iff (hK : algebraicClosure ℚ ℂ ≤ K) {a : ℚ} (ha : 0 < a) (b : ℚ) :
    Polar K k (F ∘ move ha b) ↔ Polar K k F := by
  refine ⟨fun h => ?_,fun h => h.change hK ha b⟩
  have hi : 0 < a⁻¹ := inv_pos.mpr ha
  have hx := h.change hK hi (-b/a)
  have he : move ha b ∘ move hi (-b/a) = id := by
    funext z
    apply UpperHalfPlane.ext
    change affine a b (affine a⁻¹ (-b/a) z) = (z:ℂ)
    unfold affine
    push_cast
    have h₀ : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    field_simp
    ring
  rwa [comp_assoc,he,comp_id] at hx

theorem Over.sum {ι : Type} {f : ι → ℍ → ℂ} (s : Finset ι)
    (h : ∀ i, Over K (f i)) : Over K (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact .bounded (Filter.const_boundedAtFilter _ 0)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact .add (h i) ih

theorem Polar.sum_shift (h : Polar K k F) (hK : algebraicClosure ℚ ℂ ≤ K)
    (b : ℕ → ℚ) (c : ℕ → ℂ) (hc : ∀ j, IsAlgebraic ℚ (c j)) (m : ℕ) :
    Polar K k (∑ j ∈ Finset.range m, c j • (F ∘ move (a := 1) one_pos (b j))) := by
  intro g
  simp only [SlashAction.sum_slash,ModularForm.SL_smul_slash]
  exact .sum _ (fun j => .smul (hK (mem_algebraicClosure_iff.mpr (hc j)))
    (h.change hK one_pos (b j) g))

end Coordinates

end MockCoefficients
