module

public import PeriodDimension.Spectral
public import PeriodDimension.Data

@[expose] public section
noncomputable section
namespace PeriodDimension

open Submodule Real

abbrev EvalPair := Subalgebra A (ℂ × ℂ)
abbrev MatEnd (m : ℕ) := Module.End ℂ (Fin m → ℂ)
variable {G ι : Type} [Group G]

def tate (χ : G →* ℂ) (n : ℕ) : G →* Module.End ℂ ℂ :=
  (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp (χ ^ n)

theorem line_cyclic (ρ : G →* Module.End ℂ ℂ) : cyclic ρ := by
  intro v hv
  apply eq_top_iff.mpr
  intro z _
  have e : v ∈ span ℂ (Set.range fun g => ρ g v) :=
    subset_span ⟨1, by simp⟩
  simpa [smul_eq_mul, div_mul_cancel₀ _ hv] using Submodule.smul_mem _ (z / v) e

def relations (R : EvalPair) : Prop := ∀ p ∈ R, p.1 = 0 → p.2 = 0

def periodOrbit (z : ι → ℂ) (s : Finset ι) {m : ℕ} (σ : G →* MatEnd m)
    (χ : G →* ℂ) (L : ι → MatEnd m →ₗ[ℂ] ℂ) : Prop :=
  ∀ g, ∃ R : EvalPair, relations R ∧ ((π:ℂ), χ g * (π:ℂ)) ∈ R ∧
    ∀ i ∈ s, (z i, L i (σ g)) ∈ R

/-- For every finite set use common comparison data, including the Tate line. -/
def systems (z : ι → ℂ) (d n : ℕ) : Prop :=
  ∀ s : Finset ι, ∃ (G : Type) (_ : Group G) (m : ℕ) (σ : G →* MatEnd m)
    (χ : G →* ℂ) (L : ι → MatEnd m →ₗ[ℂ] ℂ) (Y : MatEnd m),
    periodOrbit z s σ χ L ∧
    ((n:ℂ) • (1 : Module.End ℂ ℂ), Y) ∈ joint (tate χ n) σ ∧ bounded d Y

/-- A weight from a smooth projective stratum of dimension r and codimension a. -/
def strata {m : ℕ} (Y : MatEnd m) (d : ℕ) : Prop :=
  span ℂ {v | ∃ r a j : ℕ, r+a ≤ d ∧ j ≤ r ∧ Y v = ((j+a : ℕ) : ℂ) • v} = ⊤

def tateData (P : ℕ → Set ℂ) : Prop :=
  ∀ d (n : ℕ) (s : Finset (P d)), ∃ (G : Type) (_ : Group G) (m : ℕ) (σ : G →* MatEnd m)
    (χ : G →* ℂ) (L : P d → MatEnd m →ₗ[ℂ] ℂ) (Y : MatEnd m),
    periodOrbit (fun i : P d => i.val) s σ χ L ∧
    ((n:ℂ) • (1 : Module.End ℂ ℂ), Y) ∈ joint (tate χ n) σ ∧ strata Y d

/-- ρ acts on the twist V(e). The original column is acted on by χ^e ρ.
The untwisted operator X has weight zero on u. -/
def twistData (x : Plane) (P : ℕ → Set ℂ) (e : ℕ) : Prop :=
  ∀ d (s : Finset (P d)), ∃ (G : Type) (_ : Group G) (m : ℕ)
    (ρ : G →* MatEnd 2) (σ : G →* MatEnd m) (χ : G →* ℂ)
    (L : P d → MatEnd m →ₗ[ℂ] ℂ) (X : MatEnd 2) (Y : MatEnd m) (u : Plane),
    cyclic ρ ∧ u ≠ 0 ∧ X u = 0 ∧ (X - (e:ℂ) • (1 : MatEnd 2),Y) ∈ joint ρ σ ∧
    strata Y d ∧ ∀ g : G, ∃ R : EvalPair, relations R ∧ ((π:ℂ), χ g * (π:ℂ)) ∈ R ∧
      (∀ i ∈ s, (i.val, L i (σ g)) ∈ R) ∧ ∀ i, (x i,(χ g)^e * ρ g x i) ∈ R

theorem pair_eq {R : EvalPair} (hr : relations R) {a b c : ℂ}
    (h : (a,b) ∈ R) (e : (a,c) ∈ R) : b = c := by
  exact sub_eq_zero.mp (hr _ (R.sub_mem h e) (sub_self a))

theorem move_sum {z : ι → ℂ} (u : ι →₀ A) {m : ℕ} (σ : G →* MatEnd m)
    (χ : G →* ℂ) (L : ι → MatEnd m →ₗ[ℂ] ℂ) (ho : periodOrbit z u.support σ χ L)
    (n : ℕ) (e : Finsupp.linearCombination A z u = (π:ℂ)^n) (g : G) :
    tate χ n g ((π:ℂ)^n) = (∑ i ∈ u.support, (u i : ℂ) • L i) (σ g) := by
  obtain ⟨R,hr,hp,hs⟩ := ho g
  have pair : (Finsupp.linearCombination A z u,
      (∑ i ∈ u.support, (u i : ℂ) • L i) (σ g)) ∈ R := by
    have hex : ∑ i ∈ u.support, (u i) • (z i, L i (σ g)) ∈ R :=
      R.sum_mem fun i hi => R.smul_mem (hs i hi) _
    convert hex using 1
    apply Prod.ext
    · rw [Prod.fst_sum]; rfl
    · rw [Prod.snd_sum, LinearMap.sum_apply]; rfl
  rw [e] at pair
  apply pair_eq hr _ pair
  change ((π:ℂ)^n, (χ g)^n * (π:ℂ)^n) ∈ R
  simpa [mul_pow] using R.pow_mem hp n

/-- The Tate obstruction in the algebraic linear span, for any family. -/
theorem pi_obstruction (z : ι → ℂ) (d n : ℕ) (h : d < n) (hs : systems z d n) :
    (π:ℂ)^n ∉ span A (Set.range z) := by
  intro mem
  obtain ⟨u,e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp mem
  obtain ⟨G,inst,m,σ,χ,L,Y,ho,hj,hb⟩ := hs u.support
  have hp : (π:ℂ)^n ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.mpr pi_ne_zero)
  obtain ⟨k,hk,he⟩ := linear (tate χ n) σ (line_cyclic _) LinearMap.id ((π:ℂ)^n) hp
    _ (move_sum u σ χ L ho n e) _ Y hj d hb (n:ℂ) 1 one_ne_zero (by simp)
  have hnk : n = k := by exact_mod_cast he
  exact h.not_ge (hnk.symm ▸ hk)

end PeriodDimension
