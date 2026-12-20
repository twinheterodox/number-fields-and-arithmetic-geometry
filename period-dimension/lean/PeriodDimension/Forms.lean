module

public import PeriodDimension.Inertia
public import PeriodDimension.Integrals

@[expose] public section
noncomputable section
namespace PeriodDimension
open Set IntermediateField Submodule

/-- At weight d+2 use level q and trivial character or level 4q and
character of conductor four. Finitely many previous systems are
unramified at all primes above a bound depending only on them. -/
structure ModularFamily (d : ℕ) (P : ℕ → Set ℂ) (D : Words) where
  available : ℕ → Prop
  ross : ∃ bound, ∀ q : ℕ, Nat.Prime q → bound ≤ q → available q
  ramification : Finset ℂ → ℕ
  scholl : ∀ q : ℕ, Nat.Prime q → 2 < q → available q →
    ∃ (x : Plane) (C : Conductor), x ≠ 0 ∧ (∀ i, x i ∈ span A (pieces (d+1))) ∧
    ∀ U : Finset ℂ, (U : Set ℂ) ⊆ P (d+1) → ramification U < q →
    ∀ s : Finset ℂ, (s : Set ℂ) ⊆ (P d ∪ curves D) ∪ (U : Set ℂ) →
    ∃ (m p r : ℕ) (O : Orbit x s m p r), O.T.hodge d ∧ O.T.graded ∧
      O.T.inertiaLift C ∧ ((∀ g ∈ C.inertia, splits g) ∨ O.T.full)

variable {d : ℕ} {P : ℕ → Set ℂ} {D W : Words}

theorem ModularFamily.choose (M : ModularFamily d P D) (U : Finset ℂ)
    (h : (U : Set ℂ) ⊆ P (d+1)) :
    ∃ x : Plane, x ≠ 0 ∧ (∀ i, x i ∈ span A (pieces (d+1))) ∧
      finiteOrbits d ((P d ∪ curves D) ∪ (U : Set ℂ)) x := by
  obtain ⟨b,hb⟩ := M.ross
  obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes (b + M.ramification U + 3)
  obtain ⟨x,C,hx,hs,hf⟩ := M.scholl q hp (by omega) (hb q hp (by omega))
  refine ⟨x,hx,hs,?_⟩
  intro s ht
  obtain ⟨m,p,r,O,hw,hg,hi,hl⟩ := hf U h (by omega) s ht
  obtain ⟨he,hr,hn⟩ := Tangent.fresh C hi hl
  exact ⟨m,p,r,O,he,hr,hn,hw.weights,hg.flag⟩

theorem finite_support {U B : Set ℂ} (h : U.Finite) (hs : U ⊆ adjoin A B) :
    ∃ V : Finset ℂ, (V : Set ℂ) ⊆ B ∧ U ⊆ adjoin A (V : Set ℂ) := by
  classical
  let := h.fintype
  choose t ht hm using fun z : U => exists_finset_of_mem_adjoin (hs z.property)
  refine ⟨Finset.univ.biUnion t,?_,?_⟩
  · intro z hz
    obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp hz
    exact ht a ha
  intro z hz
  let a : U := ⟨z,hz⟩
  exact adjoin.mono A _ _ (show (t a : Set ℂ) ⊆ (Finset.univ.biUnion t : Finset ℂ) from
    fun _ hk => Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ a,hk⟩) (hm a)

theorem next_entry (hc : cylinders) (R : Resolution P) (hq : signedGraphs)
    (h : chen W D) (M : ModularFamily d P D)
    (U : Set ℂ) (hu : U.Finite) (hs : U ⊆ compactVolumes (d+1)) :
    ∃ z ∈ span A (compactVolumes (d+1)),
      Transcendental (adjoin A ((volumes d ∪ curves W) ∪ U)) z := by
  have he : U ⊆ adjoin A (P (d+1)) :=
    hs.trans ((compact_le _).trans ((volume_span hc R _).trans
      (span_in_field _ (subset_adjoin A _))))
  obtain ⟨V,hv,hsu⟩ := finite_support hu he
  obtain ⟨x,hx,hmem,ho⟩ := M.choose V hv
  have hm : moves ((volumes d ∪ curves W) ∪ U) x :=
    (ho.moves hx).restrict (union_subset
      ((lower_field hc R h d).trans (adjoin.mono A _ _ subset_union_left))
      (hsu.trans (adjoin.mono A _ _ subset_union_right)))
  exact ⟨x 0,span_le.mpr (pieces_span hq _) (hmem 0),hm.independent.transcendental 0⟩

theorem volume_tower (_hd : 1 ≤ d) (hc : cylinders) (R : Resolution P) (hq : signedGraphs)
    (h : chen W D) (M : ModularFamily d P D) :
    ∃ f : ℕ → ℂ, (∀ i, minimum (d+1) (f i)) ∧ AlgebraicIndependent (enlarged d W) f := by
  obtain ⟨f,hf,hi⟩ := many_volumes (next_entry hc R hq h M)
  refine ⟨f,fun i => ⟨hf i,?_⟩,hi⟩
  intro k hk hm
  let K := adjoin A (volumes d ∪ curves W)
  let a : K := ⟨f i,subset_adjoin A _ (Or.inl (volumes_mono (Nat.le_of_lt_succ hk) hm))⟩
  exact hi.transcendental i (isAlgebraic_algebraMap (algebraMap K (algebraicClosure K ℂ) a))

end PeriodDimension
