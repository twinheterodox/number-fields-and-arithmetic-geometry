module

public import Adelic.Betti

@[expose] public section
noncomputable section
namespace Adelic

variable {L : ℕ} {w : Weights} {v : Above L} {F A V : Type} [Group F] [Group A]
  [AddCommGroup V] [Module (Residue v) V] {Z : RootData w v F}
  {C : Curves v.val.p F (Residue v) A} {I : Type}

/-- Reduction in a fixed rational basis of the Lie algebra. The last
condition is the tangent vector of the curve through x at t = 0. -/
structure Comparison (B : Betti I) (Y : Geometry Z C V) (Γ : Subgroup F) where
  basis : V ≃ₗ[Residue v] (I → Residue v)
  log : F → V
  one : F
  geometric : one ∈ Γ
  order : orderOf one = v.val.p
  reduction : ∀ g ∈ B.loops, ∃ b ∈ Γ,
    basis (log (b * one * b⁻¹)) = reduceVec (Residue v) (B.adj g B.N)
  tangent : ∀ J, Y.closed J → ∀ x : F, x^v.val.p = 1 →
    (∀ t, C.exp x t ∈ J.map C.G.subtype) → log x ∈ Y.lie J

variable {B : Betti I} {Y : Geometry Z C V} {Γ : Subgroup F}

theorem Comparison.full [IsSimpleGroup F] (U : Comparison B Y Γ)
    (hn : C.Nori) (hs : spreads B.orbit v.val.p) : Γ = ⊤ := by
  let J := C.envelope Γ
  have hc : Y.closed J := (Y.envelope Γ (C.inside Γ)).1
  have ht (x : F) (hx : x ∈ Γ) (hp : x^v.val.p = 1) : U.log x ∈ Y.lie J := by
    apply U.tangent J hc x hp
    intro t
    have he : C.exp x t ∈ C.generated Γ := Subgroup.subset_closure ⟨x,hx,hp,t,rfl⟩
    exact ⟨⟨_,C.inside Γ he⟩,he,rfl⟩
  have hw : (Y.lie J).map U.basis.toLinearMap = ⊤ := by
    apply hs
    rintro _ ⟨g,hg,rfl⟩
    obtain ⟨b,hb,he⟩ := U.reduction g hg
    have hp : (b * U.one * b⁻¹)^v.val.p = 1 := by
      rw [conj_pow,← U.order,pow_orderOf_eq_one,mul_one,mul_inv_cancel]
    exact ⟨_,ht _ (Γ.mul_mem (Γ.mul_mem hb U.geometric) (Γ.inv_mem hb)) hp,he⟩
  have he : Y.lie J = ⊤ := by
    apply top_unique
    intro x _
    have hh : U.basis x ∈ (Y.lie J).map U.basis.toLinearMap := by rw [hw]; trivial
    obtain ⟨y,hy,hxy⟩ := hh
    exact U.basis.injective hxy ▸ hy
  apply C.full hn U.order
  by_contra h
  have hm := Y.smooth _ hc
  rw [he,finrank_top,Y.ambient] at hm
  exact (Y.strict _ hc h).ne hm

theorem Comparison.integral [IsSimpleGroup F] {H : Type} [Group H] [TopologicalSpace H]
    {r : H →* F} {D : Subgroup H} (hc : IsClosed (D : Set H))
    (U : Comparison B Y (D.map r)) (hn : C.Nori) (hs : spreads B.orbit v.val.p)
    (hl : LayerTest r v.val.p) : D = ⊤ :=
  hl.lifts D hc (U.full hn hs)

/-- One bound at once for the two rational realizations. -/
theorem uniform_spread (b : ∀ k, Betti (Slots k)) :
    ∃ m : ℕ, ∀ v : Place, m ≤ v.p → spreads (b v.kind).orbit v.p := by
  obtain ⟨m,hm⟩ := Filter.eventually_atTop.mp
    (Filter.eventually_all.mpr fun k => (b k).large)
  exact ⟨m,fun v hv => hm v.p hv v.kind⟩

end Adelic
