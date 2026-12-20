module

public import OnoSums.TorusImage

@[expose] public section
noncomputable section
namespace OnoSums

/-- Individual image, functoriality, Hodge and period inputs on the
selected planes. No joint surjectivity is stipulated. On the induced
CM representation the other coset exchanges the two characters. -/
structure Monodromy {U H : Type} (F : U ⊕ H → Frame) where
  Γ : Type
  Δ : Type
  connectedGroup : Group Γ
  fullGroup : Group Δ
  M : Γ → U ⊕ H → Mat 2
  period : periodOrbit F (Set.range M)
  invertible : ∀ g k, (M g (.inr k)).det ≠ 0
  multiplication : ∀ k g h, M (g*h) (.inr k) = M g (.inr k) * M h (.inr k)
  conjugation : ∀ g k, ∃ g', M g' (.inr k) 1 0 = M g (.inr k) 0 1
  columns : ∀ k, ∃ l Ω, (F (.inr k)).CMData Ω l
  torus : ∀ k, TorusComparison (fun g => M g (.inr k))
  chi : H → Δ → Bool
  distinct : Function.Injective chi
  action : Δ → Γ → Γ
  induced : ∀ d g k, ∃ c : ℂ, c ≠ 0 ∧
    M (action d g) (.inr k) = c • M (if chi k d then g⁻¹ else g) (.inr k)
  p : U → Γ →* PSLtwo
  projection : ∀ g i (a : SLtwo), (QuotientGroup.mk a : PSLtwo) = p i g →
    ∃ c : ℂ, c ≠ 0 ∧ M g (.inl i) = c • a.val
  openImage : ∀ i, Function.Surjective (p i)
  inner : innerGraphs p
  galois : GaloisData U Δ
  normal : normalizes p galois.projective

variable {U H J : Type} [Fintype U] [Fintype H] [DecidableEq U] [DecidableEq H]
    [Fintype J] {I : J → Type} [∀ j, Fintype (I j)]
    {D : ∀ j, PlaneData (I j)} {L : J → WeightLevel} {F : U ⊕ H → Frame} {a : Fourier}

theorem independent_classes (hc : ∀ j, (D j).Comparison a (L j))
    (P : Partition D L F) (T : Monodromy F)
    (B : Systems WeightLevel) (hr : realization a B) (ho : orbit B) :
    ∃ C : Classes (Σ j, I j) U H, C.label = P.label ∧ C.x = P.bases ∧ Representatives F D C ∧
      Shares D L C ∧ AlgebraicIndependent A (plusPi (parameters C L)) := by
  let _ := T.connectedGroup
  let _ := T.fullGroup
  have hd := cm_axes T.period T.columns T.conjugation
  choose q hq using fun k => ratio_exists (fun g => T.M g (.inr k))
    (fun g => T.invertible g k) (T.multiplication k) (hd k)
  have hs : signs q T.chi T.action := by
    intro d g k
    obtain ⟨c,hc,he⟩ := T.induced d g k
    apply (hq k (T.action d g)).unique
    dsimp only
    rw [he]
    apply represents.scale _ hc
    split
    · rw [← map_inv]; exact hq k _
    · exact hq k _
  have hl : lifts T.p q (Set.range T.M) :=
    fun g => ⟨T.M g,⟨g,rfl⟩,T.projection g,fun k => hq k g⟩
  obtain ⟨C,he,hx,hf,hc'⟩ := P.classify hc
  exact ⟨C,he,hx,hf,hc',independent_parameters hc hc' B hr ho F hf _ T.period T.p T.openImage
    T.inner T.galois T.normal q (fun k => torus_surjective (T.torus k) (hq k))
    T.chi T.distinct T.action hs hl⟩

end OnoSums
