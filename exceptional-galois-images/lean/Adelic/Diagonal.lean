module

public import Adelic.Borel

@[expose] public section
noncomputable section
namespace Adelic
open Finset

variable {k I V H : Type} [Field k] [Fintype I] [AddCommGroup V] [Module k V] [Group H]

/-- Polynomial interpolation on the distinct eigenvalues. No condition
on the subspace in a repeated block is required. -/
theorem diagonal (W : Submodule k (I → k)) (a b : I → k)
    (h : ∀ x ∈ W, a*x ∈ W) (he : ∀ i j, a i = a j → b i = b j) :
    ∀ x ∈ W, b*x ∈ W := by
  classical
  suffices hh : ∀ s : Finset k, ∀ f : I → k, (∀ i j, a i = a j → f i = f j) →
      ∀ x ∈ W, (∀ i, a i ∉ s → x i = 0) → f*x ∈ W from
    fun x hx => hh (univ.image a) b he x hx (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro f _ x _ hx
    have : x = 0 := funext fun i => hx i (notMem_empty _)
    rw [this,mul_zero]
    exact W.zero_mem
  | @insert c s _ ih =>
    intro f hf x hx hs
    by_cases hy : ∃ j, a j = c
    · obtain ⟨j,rfl⟩ := hy
      let g := fun i => (f i - f j) / (a i - a j)
      have hx' : a*x - a j • x ∈ W := W.sub_mem (h x hx) (W.smul_mem _ hx)
      have hh : ∀ i, a i ∉ s → (a*x - a j • x) i = 0 := by
        intro i hi
        by_cases hij : a i = a j
        · simp [hij]
        simp [hs i (by simp [hi,hij])]
      have hy' := ih g (by intro i k hik; simp [g,hik,hf i k hik]) _ hx' hh
      have eq : f*x = g*(a*x - a j • x) + f j • x := by
        funext i
        simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
        by_cases hij : a i = a j
        · rw [hf i j hij,hij,sub_self,mul_zero,zero_add]
        rw [← sub_mul,← mul_assoc,show g i * (a i - a j) = f i - f j from
          div_mul_cancel₀ _ (sub_ne_zero.mpr hij)]
        ring
      rw [eq]
      exact W.add_mem hy' (W.smul_mem _ hx)
    · apply ih f hf x hx
      intro i hn
      exact hs i (by simp [hn,show a i ≠ c from fun e => hy ⟨i,e⟩])

def stabilizes (ρ : H →* (V ≃ₗ[k] V)) (W : Submodule k V) : Subgroup H where
  carrier := {g | ∀ x, x ∈ W ↔ ρ g x ∈ W}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh x
    rw [map_mul,mul_apply_eq_comp]
    exact (hh x).trans (hg _)
  inv_mem' := by
    intro g hg x
    have hx := hg (ρ g⁻¹ x)
    rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one] at hx
    exact hx.symm

structure Diagonalizes {Ω : Type} [AddCommGroup Ω] (ρ : H →* (V ≃ₗ[k] V)) (w : I → Ω)
    (s : H) (t : Eval Ω k) (T : Subgroup H) where
  basis : V ≃ₗ[k] (I → k)
  m : ℕ
  inj : Function.Injective (fun z : k => z^m)
  power : ∀ x i, basis (ρ (s^m) x) i = wt t (w i)^m * basis x i
  action : ∀ g ∈ T, ∃ u : Eval Ω k, ∀ x i, basis (ρ g x) i = wt u (w i) * basis x i

theorem Diagonalizes.preserve {Ω : Type} [AddCommGroup Ω] {ρ : H →* (V ≃ₗ[k] V)}
    {w : I → Ω} {s : H} {t : Eval Ω k} {T : Subgroup H}
    (D : Diagonalizes ρ w s t T) (ht : Separates w t)
    {W : Submodule k V} (hs : s ∈ stabilizes ρ W) : T ≤ stabilizes ρ W := by
  let a := fun i => wt t (w i)^D.m
  let W' := W.map D.basis.toLinearMap
  have ha : ∀ x ∈ W', a*x ∈ W' := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨_,(((stabilizes ρ W).pow_mem hs D.m) y).mp hy,funext (D.power y)⟩
  have hg : ∀ g ∈ T, ∀ x ∈ W, ρ g x ∈ W := by
    intro g hg x hx
    obtain ⟨u,hu⟩ := D.action g hg
    have h := diagonal W' a (fun i => wt u (w i)) ha
      (fun i j hij => congrArg (wt u) (ht i j (D.inj hij))) (D.basis x) ⟨x,hx,rfl⟩
    obtain ⟨y,hy,he⟩ := h
    have : y = ρ g x := D.basis.injective (he.trans (funext (hu x)).symm)
    exact this ▸ hy
  intro g h x
  refine ⟨hg g h x,fun hx => ?_⟩
  have hy := hg g⁻¹ (T.inv_mem h) _ hx
  rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one] at hy
  exact hy

end Adelic

namespace Adelic
open Finset

variable {k A W : Type} [Field k] [Group A] [Fintype A] [AddCommGroup W] [Module k W]

/-- The first central operator and the diagonal action. -/
structure Frame (k A W : Type) [Field k] [Group A] [AddCommGroup W] [Module k W] where
  z : Module.End k W
  diag : A →* (W ≃ₗ[k] W)
  invol : ∀ x, z (z x) = x
  commute : ∀ a x, z (diag a x) = diag a (z x)

namespace Frame
variable (D : Frame k A W)

def avg : W →ₗ[k] W :=
  (Fintype.card A : k)⁻¹ • ∑ a : A, (D.diag a).toLinearMap

def P : W →ₗ[k] W := (2 : k)⁻¹ • (D.avg - D.z.comp D.avg)

variable [CharZero k]

/-- Yun (4.13) in a basis of the faithful fibre, and the scalar
commutant of the irreducible frame representation. -/
structure OddBlock (D : Frame k A W) (J V : Type) [AddCommGroup V] [Module k V] where
  act : A →* (V ≃ₗ[k] V)
  embed : (J → Module.End k V) →ₗ[k] W
  injective : Function.Injective embed
  odd : ∀ y, D.z y = -y ↔ y ∈ LinearMap.range embed
  transform : ∀ a f, D.diag a (embed f) = embed (fun i =>
    (act a).toLinearMap.comp ((f i).comp (act a).symm.toLinearMap))
  schur : ∀ u : Module.End k V, (∀ a v, act a (u v) = u (act a v)) →
    ∃ c : k, u = c • LinearMap.id

namespace OddBlock
variable {D} {V J : Type} [AddCommGroup V] [Module k V] (U : OddBlock D J V)

def scalar : (J → k) →ₗ[k] W := U.embed.comp
  ({ toFun := fun f i => f i • LinearMap.id
     map_add' := by intros; ext; simp [add_smul]
     map_smul' := by intros; ext; simp [smul_smul] } : (J → k) →ₗ[k] (J → Module.End k V))

end OddBlock
end Frame
end Adelic
