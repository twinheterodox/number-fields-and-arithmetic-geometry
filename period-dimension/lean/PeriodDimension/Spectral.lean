module

public import PeriodDimension.Joint

@[expose] public section
noncomputable section
namespace PeriodDimension

open Submodule

variable {G T W : Type} [Group G]
  [AddCommGroup T] [Module ℂ T] [AddCommGroup W] [Module ℂ W]

def bounded (d : ℕ) (Y : Module.End ℂ W) : Prop :=
  span ℂ {w : W | ∃ k : ℕ, k ≤ d ∧ Y w = (k : ℂ) • w} = ⊤

def sieve (X : Module.End ℂ T) : ℕ → Module.End ℂ T
  | 0 => X
  | k+1 => (X - ((k+1 : ℕ) : ℂ) • 1) * sieve X k

theorem joint_sieve (ρ : G →* Module.End ℂ T) (σ : G →* Module.End ℂ W)
    {X Y} (hj : (X,Y) ∈ joint ρ σ) (d : ℕ) :
    (sieve X d, sieve Y d) ∈ joint ρ σ := by
  have id : ((1 : Module.End ℂ T), (1 : Module.End ℂ W)) ∈ joint ρ σ :=
    subset_span ⟨1, by simp⟩
  induction d with
  | zero => exact hj
  | succ d ih =>
    exact joint_mul ρ σ ((joint ρ σ).sub_mem hj
      ((joint ρ σ).smul_mem ((d+1 : ℕ) : ℂ) id)) ih

theorem sieve_eigen (X : Module.End ℂ T) (v : T) (a : ℂ) (hx : X v = a • v) (d : ℕ) :
    sieve X d v = (∏ i ∈ Finset.range (d+1), (a - (i:ℂ))) • v := by
  induction d with
  | zero => simp [sieve, hx]
  | succ d ih =>
    rw [sieve, Finset.prod_range_succ _ (d+1)]
    simp only [mul_apply_eq_comp, ih, map_smul,
      LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, hx, sub_smul, mul_smul]

theorem sieve_zero (d : ℕ) (Y : Module.End ℂ W) (hb : bounded d Y) :
    sieve Y d = 0 := by
  have sub : span ℂ {w : W | ∃ k : ℕ, k ≤ d ∧ Y w = (k : ℂ) • w} ≤
      LinearMap.ker (sieve Y d) := by
    apply span_le.mpr
    rintro w ⟨k,hk,h⟩
    change sieve Y d w = 0
    rw [sieve_eigen _ _ _ h]
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) (sub_self _),
      zero_smul]
  rw [hb] at sub
  exact LinearMap.ext fun x => sub (mem_top : x ∈ (⊤ : Submodule ℂ W))

/-- The linear obstruction, using a single joint operator with the prescribed weights. -/
theorem linear (ρ : G →* Module.End ℂ T) (σ : G →* Module.End ℂ W)
    (hs : cyclic ρ) (r : T →ₗ[ℂ] ℂ) (v : T) (hne : r v ≠ 0)
    (L : Module.End ℂ W →ₗ[ℂ] ℂ) (eq : ∀ g, r (ρ g v) = L (σ g))
    (X : Module.End ℂ T) (Y : Module.End ℂ W) (hj : (X,Y) ∈ joint ρ σ)
    (d : ℕ) (hb : bounded d Y) (a : ℂ) (u : T) (hu : u ≠ 0) (hx : X u = a • u) :
    ∃ k : ℕ, k ≤ d ∧ a = (k : ℂ) := by
  have he := transfer ρ σ hs r v hne L eq (joint_sieve ρ σ hj d) (sieve_zero d Y hb)
  have hz := sieve_eigen X u a hx d
  rw [he, LinearMap.zero_apply, eq_comm, smul_eq_zero] at hz
  obtain ⟨k,hk,ha⟩ := Finset.prod_eq_zero_iff.mp (hz.resolve_right hu)
  exact ⟨k, Nat.le_of_lt_succ (Finset.mem_range.mp hk), sub_eq_zero.mp ha⟩

end PeriodDimension
