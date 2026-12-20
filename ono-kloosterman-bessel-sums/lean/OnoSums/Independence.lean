module

public import OnoSums.Exclusion

@[expose] public section
noncomputable section
namespace OnoSums

variable {Γ Δ U H J : Type} [Group Γ] [Group Δ] [Fintype U] [Fintype H]
    [DecidableEq U] [DecidableEq H] [Fintype J] {I : J → Type}
    [∀ j, Fintype (I j)] {L : J → WeightLevel} {D : ∀ j, PlaneData (I j)}
    {C : Classes (Σ j, I j) U H} {a : Fourier}

/-- The non-CM slope comes from the chosen representative. Each chosen
scale is present in the list, including just one CM plane per field. -/
structure Representatives (F : U ⊕ H → Frame) (D : ∀ j, PlaneData (I j))
    (C : Classes (Σ j, I j) U H) : Prop where
  slopes : ∀ i, (F (.inl i)).b = C.beta i
  scales : ∀ k, ∃ j i, (D j).t i = (F k).t

theorem independent_parameters
    (hc : ∀ j, (D j).Comparison a (L j)) (hs : Shares D L C)
    (B : Systems WeightLevel) (hr : realization a B) (ho : orbit B)
    (F : U ⊕ H → Frame) (hf : Representatives F D C)
    (G : Set (U ⊕ H → Mat 2)) (hor : periodOrbit F G)
    (p : U → Γ →* PSLtwo) (hp : ∀ i, Function.Surjective (p i))
    (hi : innerGraphs p) (d : GaloisData U Δ) (hn : normalizes p d.projective)
    (q : H → Γ →* ℂˣ) (hq : ∀ k, Function.Surjective (q k))
    (chi : H → Δ → Bool) (hd : Function.Injective chi)
    (action : Δ → Γ → Γ) (ha : signs q chi action) (hl : lifts p q G) :
    AlgebraicIndependent A (plusPi (parameters C L)) := by
  have he := exclude_graphs p hp hi d hn
  have hG := projective_image p q G hp he hq chi hd action ha hl
  apply joint_independence hc hs B hr ho
  apply replace_parameters F G hor hG
  rw [parameters,gen_sum,← hs.positive]
  apply gen_le.mpr
  rintro (k|u)
  · obtain ⟨j,i,h⟩ := hf.scales k
    rw [selected,Sum.elim_inl,← h]
    exact le_sup_left (a := planeField D .ordinary) (b := gen C.beta) (planes_le.mp le_rfl j i)
  · rw [selected,Sum.elim_inr,hf.slopes]
    exact le_sup_right (a := planeField D .ordinary) (b := gen C.beta) (in_gen C.beta u)

end OnoSums
