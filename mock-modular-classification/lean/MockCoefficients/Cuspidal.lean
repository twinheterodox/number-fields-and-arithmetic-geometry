module

public import MockCoefficients.Descent

@[expose] public section
noncomputable section
namespace MockCoefficients
open Function


namespace Arcs
open Complex Filter MeasureTheory Set
open UpperHalfPlane hiding I
open scoped Matrix Modular MatrixGroups ModularForm Topology Classical

open scoped Manifold

theorem Expansion.holomorphic {w : ℝ} {d : ℕ} {f : ℍ → ℂ} (h : Expansion w d f) :
    MDiff f := by
  have hq : MDiff (fun z : ℍ => Periodic.qParam w z ^ d) :=
    (Function.Periodic.differentiable_qParam.mdifferentiable.comp mdifferentiable_coe).pow _
  have e : f = fun z => clear w d f z / Periodic.qParam w z ^ d := by
    funext z
    rw [clear]
    field_simp [Periodic.qParam_ne_zero]
  rw [e]
  exact h.hol.div hq fun z => pow_ne_zero d (Periodic.qParam_ne_zero _)

theorem Expansion.vanish {w : ℝ} {d : ℕ} {f : ℍ → ℂ} (h : Expansion w d f)
    (he : ∀ l ≤ d, entry w d f l = 0) : IsZeroAtImInfty f := by
  have ht (z : ℍ) :
      HasSum (fun n => entry w d f (n+d) • Periodic.qParam w z ^ n) (f z) := by
    have hs := (hasSum_nat_add_iff' d).mpr (hasSum_qExpansion h.width h.per h.hol h.bdd z)
    have ha : ∑ i ∈ Finset.range d, entry w d f i • Periodic.qParam w z ^ i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [he i (Finset.mem_range.mp hi).le,zero_smul]
    unfold entry at ha
    rw [ha,sub_zero] at hs
    have hh := hs.mul_right (Periodic.qParam w z ^ d)⁻¹
    rw [show clear w d f z * (Periodic.qParam w z ^ d)⁻¹ = f z by
      rw [clear]
      field_simp [Periodic.qParam_ne_zero]] at hh
    simpa only [entry,smul_eq_mul,pow_add,mul_assoc,mul_inv_cancel₀
      (pow_ne_zero d (Periodic.qParam_ne_zero _)),mul_one] using hh
  have hh := tendsto_atImInfty_of_hasSum_qExpansion (c := fun n => entry w d f (n+d))
    h.width ht
  rw [zero_add,he d le_rfl] at hh
  exact hh

namespace Family
variable {ι : Type} [Fintype ι] {Γ : Subgroup Change} {k : ℕ}
  (V : Family ι Γ k)

def cusp (x : ι → ℂ) (hx : ∀ g l, l ≤ V.depth g → V.localCoeff x g l = 0) :
    CuspForm Γ k where
  toFun := restrictH (V.total x)
  slash_action_eq' := by
    rintro _ ⟨g,hg,rfl⟩
    exact V.invariant x g hg
  holo' := (V.atInfinity x 0).1.holomorphic
  zero_at_cusps' := by
    intro c hc
    have hc' : IsCusp c 𝒮ℒ := hc.mono (by rintro _ ⟨g,_,rfl⟩; exact ⟨g,rfl⟩)
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc']
    intro g _
    have h := (V.localEntry x g⁻¹ 0).1.vanish (hx _)
    rw [atCusp,inv_inv] at h
    exact h

end Family
end Arcs


namespace Arcs
open Complex Filter MeasureTheory Set
open UpperHalfPlane hiding I
open scoped Matrix Modular MatrixGroups ModularForm Topology Classical

open scoped Manifold

namespace Family
variable {ι : Type} [Fintype ι] {Γ : Subgroup Change} {k : ℕ}
  (V : Family ι Γ k) {K : IntermediateField ℚ ℂ}

theorem split_cusp (hk : V.over K)
    (hz : ∀ g i, V.localRow g (V.depth g) i = 0)
    {c : ι → ℂ} (hp : ∀ g l, l < V.depth g → V.localCoeff c g l ∈ K) :
    ∃ (b : ι → ℂ) (f : CuspForm Γ k), (∀ i, b i ∈ K) ∧
      (∀ g l, V.localCoeff b g l ∈ K) ∧
      restrictH (V.total c) = restrictH (V.total b) + (f : ℍ → ℂ) := by
  obtain ⟨b,hb,he,hs,hh⟩ := V.polar_lift hk hz hp
  refine ⟨b,V.cusp (c-b) hh,hb,he,?_⟩
  change _ = _ + restrictH (V.total (c-b))
  rw [hs]
  funext z
  simp [restrictH]

/-- The derivative rows determine the full polar field of the original form,
as each polar coefficient is scaled by a nonzero algebraic number. -/
theorem field_inclusion [Γ.FiniteIndex] {P : Type}
    (hi : LinearIndependent ℂ (fun i => restrictH (V.F i)))
    (hz : ∀ i, laurent (V.F i) V.d 0 = 0)
    (hk : V.over K) (hb : ∀ n i, V.positive n i ∈ K)
    (g : P → Change) (l : P → ℕ) (x : ι → ℂ) (a : ℕ → ℂ) (v : P → ℂ) (r : ℕ)
    (ha : ∀ n, laurent (V.total x) V.d (n+1) = (n+1 : ℂ)^(r+1) * a n)
    (hv : ∀ p, ∃ c : ℂ, c ∈ K ∧ c ≠ 0 ∧ V.localCoeff x (g p) (l p) = c * v p) :
    generated K v ≤ generated K a := by
  refine polar_descent V.positive (fun p => V.localRow (g p) (l p)) hb
    (fun p => hk (g p) (l p)) (V.faithful hi hz) x a v r ?_ ?_
  · intro n
    exact (V.atInfinity x n).2.symm.trans (ha n)
  intro p
  obtain ⟨c,hc,hne,he⟩ := hv p
  exact ⟨c,hc,hne,(V.localEntry x (g p) (l p)).2.symm.trans he⟩

end Family
end Arcs

end MockCoefficients
