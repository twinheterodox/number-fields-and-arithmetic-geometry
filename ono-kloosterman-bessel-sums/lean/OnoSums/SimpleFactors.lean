module

public import OnoSums.Projective

@[expose] public section
noncomputable section
namespace OnoSums

variable {Γ S U : Type} [Group Γ] [Group S] [IsSimpleGroup S]

/-- Two surjections onto a simple group either give a graph or
allow arbitrary values on one factor with the other trivial. -/
theorem pair_projection (p q : Γ →* S) (hp : Function.Surjective p)
    (hq : Function.Surjective q)
    (h : ∀ e : S ≃* S, ¬ ∀ g, p g = e (q g)) :
    q.ker.map p = ⊤ := by
  have hn : (q.ker.map p).Normal := Subgroup.Normal.map inferInstance p hp
  refine (hn.eq_bot_or_eq_top _).resolve_left fun hb => ?_
  have hle : q.ker ≤ p.ker := by
    intro g hg
    exact Subgroup.mem_bot.mp (hb ▸ Subgroup.mem_map_of_mem p hg)
  let e : S →* S := q.liftOfSurjective hq ⟨p,hle⟩
  have he (g : Γ) : e (q g) = p g :=
    q.liftOfRightInverse_comp_apply _ _ ⟨p,hle⟩ g
  have hs : Function.Surjective e := by
    intro x
    obtain ⟨g,rfl⟩ := hp x
    exact ⟨q g,he g⟩
  have hi : Function.Injective e := by
    apply (MonoidHom.ker_eq_bot_iff e).mp
    refine (Subgroup.Normal.eq_bot_or_eq_top e.ker).resolve_right ?_
    intro ht
    obtain ⟨x,hx⟩ := exists_ne (1 : S)
    obtain ⟨g,rfl⟩ := hs x
    exact hx (show g ∈ e.ker by rw [ht]; trivial)
  exact h (MulEquiv.ofBijective e ⟨hi,hs⟩) fun g => (he g).symm

variable (p : U → Γ →* S)
    (hp : ∀ i, Function.Surjective (p i))
    (hs : ∀ i j, i ≠ j → ∀ e : S ≃* S, ¬ ∀ g, p i g = e (p j g))
    (hc : commutator S = ⊤)

include hp hs hc in
theorem isolate_factor (i : U) (s : Finset U) (hi : i ∉ s) :
    (commutator Γ ⊓ ⨅ j ∈ s, (p j).ker).map (p i) = ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty,not_false_eq_true,iInf_neg,iInf_top,inf_top_eq]
    rw [map_commutator_of_surjective (hp i),hc]
  | @insert j s _ ih =>
    rw [Finset.mem_insert,not_or] at hi
    have hj := pair_projection (p i) (p j) (hp i) (hp j) (hs i j hi.1)
    rw [Finset.iInf_insert,← inf_assoc,inf_right_comm]
    have : (⨅ j ∈ s, (p j).ker).Normal := Subgroup.normal_iInf_normal fun _ =>
      Subgroup.normal_iInf_normal fun _ => inferInstance
    apply top_unique
    refine le_trans ?_ (Subgroup.map_mono (Subgroup.commutator_le_inf _ _))
    rw [Subgroup.map_commutator,ih hi.2,hj,← commutator_def,hc]

include hp hs hc in
theorem simple_product (s : Finset U) (x : U → S) :
    ∃ g ∈ commutator Γ, ∀ i ∈ s, p i g = x i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,(commutator Γ).one_mem,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨g,hg,hp'⟩ := ih
    have hm : x i * (p i g)⁻¹ ∈ (commutator Γ ⊓ ⨅ j ∈ s, (p j).ker).map (p i) := by
      rw [isolate_factor p hp hs hc i s hi]
      trivial
    obtain ⟨a,ha,he⟩ := Subgroup.mem_map.mp hm
    refine ⟨a*g,(commutator Γ).mul_mem ha.1 hg,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [map_mul,he,inv_mul_cancel_right]
    · have hj' : a ∈ (p j).ker := Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp ha.2 j) hj
      rw [map_mul,MonoidHom.mem_ker.mp hj',one_mul,hp' j hj]

end OnoSums
