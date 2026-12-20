module

public import OnoSums.Lattices

@[expose] public section
noncomputable section
namespace OnoSums
open Polynomial

/-- A path cocycle and its evaluations at finite endpoints in the cusp
orbit. Splitting the path at the intermediate cusp supplies the two
endpoint values on the right. -/
structure Paths (r : ℕ) (Ω : ℂ) where
  Γ : Type
  R : Γ → ℂ[X]
  deg : ∀ δ, (R δ).degree < ↑(r+1 : ℕ)
  x : Γ → A
  finite : Γ → Prop
  L : Γ → ℂ
  lattices : ∀ γ, finite γ → Nonempty (LatticeData (r+1) Ω (L γ))
  mellin : ∀ γ, finite γ → (R γ).eval (x γ : ℂ) = ((- (r.factorial : A) : A) : ℂ) * L γ
  level : ℕ
  pos : 0 < level
  lower : ∀ j : ℕ, 0 < j → ∃ η, finite η ∧ x η = ((level : A) * (j : A))⁻¹
  cocycle : ∀ δ η, finite η → x η ≠ x δ → ∃ (γ : Γ) (c : A), finite γ ∧
    (R η).eval (x η : ℂ) = (c : ℂ)^r * (R γ).eval (x γ : ℂ) + (R δ).eval (x η : ℂ)

namespace Paths
variable {r : ℕ} {Ω : ℂ} (P : Paths r Ω) (hΩ : Ω ≠ 0)
theorem nodes (δ : P.Γ) : ∃ v : Fin (r+1) → A, Function.Injective v ∧ ∀ i,
    ∃ (γ η : P.Γ) (c : A), P.finite γ ∧ P.finite η ∧ P.x η = v i ∧
      (P.R η).eval (v i : ℂ) =
        (c : ℂ)^r * (P.R γ).eval (P.x γ : ℂ) + (P.R δ).eval (v i : ℂ) := by
  let f (j : ℕ) : A := ((P.level : A) * ((j+1 : ℕ) : A))⁻¹
  have hn : (P.level : A) ≠ 0 := Nat.cast_ne_zero.mpr P.pos.ne'
  have hi : Function.Injective f := by
    intro i j he
    have hh := mul_left_cancel₀ hn (inv_injective he)
    exact Nat.succ.inj (Nat.cast_injective (R := A) hh)
  have hs := (Set.infinite_range_of_injective hi).sdiff (Set.finite_singleton (P.x δ))
  let e := Set.Infinite.natEmbedding _ hs
  refine ⟨fun i => (e i.val).val,Subtype.val_injective.comp (e.injective.comp Fin.val_injective),?_⟩
  intro i
  obtain ⟨⟨j,hj⟩,hne⟩ := (e i.val).property
  obtain ⟨η,hη,hx⟩ := P.lower (j+1) (Nat.succ_pos _)
  have he : P.x η = (e i.val).val := hx.trans hj
  obtain ⟨γ,c,hγ,hc⟩ := P.cocycle δ η hη (fun h => hne (he.symm.trans h))
  rw [he] at hc
  exact ⟨γ,η,c,hγ,hη,he,hc⟩

include hΩ

theorem at_cusp {γ : P.Γ} (h : P.finite γ) :
    Scaled (Ω^(r+1)) ((P.R γ).eval (P.x γ : ℂ)) := by
  rw [P.mellin γ h]
  exact Scaled.mul _ (additive_value hΩ (P.lattices γ h).some)

theorem coefficients (δ : P.Γ) (n : ℕ) : Scaled (Ω^(r+1)) ((P.R δ).coeff n) := by
  obtain ⟨v,hv,hn⟩ := P.nodes δ
  refine Scaled.interpolate hv (P.deg δ) (fun i => ?_) n
  obtain ⟨γ,η,c,hγ,hη,he,hs⟩ := hn i
  have h := P.at_cusp hΩ hη
  rw [he,hs] at h
  have hc := Scaled.mul (c^r) (P.at_cusp hΩ hγ)
  change Scaled _ ((c : ℂ)^r * _) at hc
  simpa using h.sub hc

/-- Algebraic coordinate on a cohomology class measured by finitely
many coefficients of its polynomial-valued cocycle. -/
def coordinate (x : ℂ) : Prop :=
  ∃ (m : ℕ) (u : Fin m → A) (δ : Fin m → P.Γ) (n : Fin m → ℕ),
    x = row u (fun i => (P.R (δ i)).coeff (n i))

theorem column {x : ℂ} (hc : P.coordinate x) : Scaled (Ω^(r+1)) x := by
  obtain ⟨m,u,δ,n,rfl⟩ := hc
  exact Scaled.linear _ (fun i => P.coefficients hΩ (δ i) (n i))

end Paths
end OnoSums
