module

public import PeriodDimension.Spectral

@[expose] public section
noncomputable section
namespace PeriodDimension

open Submodule Real

abbrev A := algebraicClosure ℚ ℂ
abbrev EvalPair := Subalgebra A (ℂ × ℂ)
abbrev MatEnd (m : ℕ) := Module.End ℂ (Fin m → ℂ)
variable {G ι : Type} [Group G]

def tate (χ : G →* ℂ) (n : ℕ) : G →* Module.End ℂ ℂ where
  toFun g := (χ g)^n • 1
  map_one' := by simp
  map_mul' g h := by simp [mul_pow, smul_smul, mul_comm]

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
  simpa [tate, mul_pow, smul_eq_mul] using R.pow_mem hp n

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
