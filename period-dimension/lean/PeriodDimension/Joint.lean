module

public import Mathlib

@[expose] public section
noncomputable section
namespace PeriodDimension

open Submodule

variable {G T W : Type} [Group G]
  [AddCommGroup T] [Module ℂ T] [AddCommGroup W] [Module ℂ W]

def joint (ρ : G →* Module.End ℂ T) (σ : G →* Module.End ℂ W) :=
  span ℂ (Set.range fun g => (ρ g, σ g))

def cyclic (ρ : G →* Module.End ℂ T) : Prop :=
  ∀ v : T, v ≠ 0 → span ℂ (Set.range fun g => ρ g v) = ⊤

theorem joint_mul (ρ : G →* Module.End ℂ T) (σ : G →* Module.End ℂ W)
    {a b} (ha : a ∈ joint ρ σ) (hb : b ∈ joint ρ σ) : a * b ∈ joint ρ σ := by
  unfold joint at *
  induction ha, hb using Submodule.span_induction₂ with
  | mem_mem _ _ hx hy =>
    obtain ⟨g,rfl⟩ := hx
    obtain ⟨h,rfl⟩ := hy
    exact subset_span ⟨g*h, by simp⟩
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ h k => rw [add_mul]; exact add_mem h k
  | add_right _ _ _ _ _ _ h k => rw [mul_add]; exact add_mem h k
  | smul_left a _ _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a h
  | smul_right a _ _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ a h

theorem spans_zero (ρ : G →* Module.End ℂ T) (hs : cyclic ρ)
    {x : T} (hx : x ≠ 0) (L : T →ₗ[ℂ] W) (h : ∀ g, L (ρ g x) = 0) (z : T) :
    L z = 0 := by
  have hsub : span ℂ (Set.range fun g => ρ g x) ≤ LinearMap.ker L :=
    span_le.mpr <| by rintro _ ⟨g,rfl⟩; exact h g
  rw [hs _ hx] at hsub
  exact hsub (mem_top : z ∈ (⊤ : Submodule ℂ T))

/-- If a nonzero matrix coefficient of a simple representation factors through
the matrices of σ, every joint operator vanishing on σ also vanishes on ρ. -/
theorem transfer (ρ : G →* Module.End ℂ T) (σ : G →* Module.End ℂ W)
    (hs : cyclic ρ) (r : T →ₗ[ℂ] ℂ) (v : T) (hne : r v ≠ 0)
    (L : Module.End ℂ W →ₗ[ℂ] ℂ) (eq : ∀ g, r (ρ g v) = L (σ g))
    {X Y} (hj : (X,Y) ∈ joint ρ σ) (hz : Y = 0) : X = 0 := by
  have all : ∀ a ∈ joint ρ σ, r (a.1 v) = L a.2 := by
    intro a ha
    unfold joint at ha
    induction ha using Submodule.span_induction with
    | mem _ h => obtain ⟨g,rfl⟩ := h; exact eq g
    | zero => simp
    | add _ _ _ _ h k => simp [h,k]
    | smul _ _ _ h => simp [h]
  have base : ∀ g, (ρ g, σ g) ∈ joint ρ σ := fun g => subset_span ⟨g,rfl⟩
  have hv : v ≠ 0 := by rintro rfl; simp at hne
  have aux : ∀ h, X (ρ h v) = 0 := by
    intro h
    by_contra hh
    apply hne
    refine spans_zero ρ hs hh r (fun g => ?_) v
    have e := all _ (joint_mul ρ σ (base g) (joint_mul ρ σ hj (base h)))
    simpa [hz] using e
  exact LinearMap.ext (spans_zero ρ hs hv X aux)

end PeriodDimension
