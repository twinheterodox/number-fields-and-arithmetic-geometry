module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section
noncomputable section

namespace Adelic

variable {Γ H S T : Type} [Group Γ] [Group H] [Group S] [Group T]

/-- A surjection between simple groups is invertible. -/
theorem simple_equiv [IsSimpleGroup T] [Nontrivial S] (e : T →* S)
    (hs : Function.Surjective e) : Function.Bijective e := by
  refine ⟨(MonoidHom.ker_eq_bot_iff e).mp ?_,hs⟩
  refine (Subgroup.Normal.eq_bot_or_eq_top e.ker).resolve_right ?_
  intro ht
  obtain ⟨x,hx⟩ := exists_ne (1 : S)
  obtain ⟨g,rfl⟩ := hs x
  exact hx (show g ∈ e.ker by rw [ht]; trivial)

/-- A graph relation follows even from inclusion of the residual kernels. -/
theorem graph_of_le [IsSimpleGroup T] [Nontrivial S] (p : Γ →* S) (q : Γ →* T)
    (hp : Function.Surjective p) (hq : Function.Surjective q) (hle : q.ker ≤ p.ker) :
    ∃ e : T ≃* S, ∀ g, p g = e (q g) := by
  let e : T →* S := q.liftOfSurjective hq ⟨p,hle⟩
  have he (g : Γ) : e (q g) = p g :=
    q.liftOfRightInverse_comp_apply _ _ ⟨p,hle⟩ g
  have hs : Function.Surjective e := by
    intro x
    obtain ⟨g,rfl⟩ := hp x
    exact ⟨q g,he g⟩
  exact ⟨MulEquiv.ofBijective e (simple_equiv e hs),fun g => (he g).symm⟩

/-- The two targets can be different simple groups. -/
theorem pair_projection [IsSimpleGroup S] [IsSimpleGroup T] (p : Γ →* S) (q : Γ →* T)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (h : p.ker ≠ q.ker) : q.ker.map p = ⊤ := by
  have hn : (q.ker.map p).Normal := Subgroup.Normal.map inferInstance p hp
  refine (hn.eq_bot_or_eq_top _).resolve_left fun hb => ?_
  have hle : q.ker ≤ p.ker := by
    intro g hg
    exact Subgroup.mem_bot.mp (hb ▸ Subgroup.mem_map_of_mem p hg)
  obtain ⟨e,he⟩ := graph_of_le p q hp hq hle
  apply h
  ext g
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,he,← map_one e,e.injective.eq_iff]

theorem simple_perfect [IsSimpleGroup S] (h : ¬ IsMulCommutative S) :
    commutator S = ⊤ :=
  (Subgroup.Normal.eq_bot_or_eq_top _).resolve_left
    (fun he => h ((commutator_eq_bot_iff S).mp he))

/-- An independent pair can be read in either direction. -/
theorem flip_projection (p : Γ →* S) (f : Γ →* H)
    (hp : Function.Surjective p) (h : p.ker.map f = ⊤) : f.ker.map p = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨g,rfl⟩ := hp x
  have hg : (f g)⁻¹ ∈ p.ker.map f := by rw [h]; trivial
  obtain ⟨a,ha,he⟩ := Subgroup.mem_map.mp hg
  exact Subgroup.mem_map.mpr ⟨a*g,by rw [MonoidHom.mem_ker,map_mul,he,inv_mul_cancel],
    by rw [map_mul,MonoidHom.mem_ker.mp ha,one_mul]⟩

variable [TopologicalSpace Γ] [CompactSpace Γ] [TopologicalSpace H] [T2Space H]

/-- The integral lifting condition used at a single place. -/
def Lifts (r : H →* S) : Prop :=
  ∀ D : Subgroup H, IsClosed (D : Set H) → D.map r = ⊤ → D = ⊤

theorem Lifts.projection {r : H →* S} (hl : Lifts r) {f : Γ →* H}
    (hf : Continuous f) {K : Subgroup Γ} (hK : IsClosed (K : Set Γ))
    (h : K.map (r.comp f) = ⊤) : K.map f = ⊤ :=
  hl _ ((hK.isCompact.image hf).isClosed) (by rw [Subgroup.map_map,h])

variable {ι : Type} {G F : ι → Type} [∀ i, Group (G i)] [∀ i, Group (F i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, T2Space (G i)]
    (f : ∀ i, Γ →* G i) (r : ∀ i, G i →* F i)

def trivialOn (s : Finset ι) : Subgroup Γ := ⨅ j ∈ s, (f j).ker

omit [CompactSpace Γ] in
theorem closed_trivialOn (hf : ∀ i, Continuous (f i)) (s : Finset ι) :
    IsClosed (trivialOn f s : Set Γ) := by
  simp only [trivialOn,Subgroup.coe_iInf]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (hf i) continuous_const

omit [TopologicalSpace Γ] [CompactSpace Γ] [∀ i, T2Space (G i)] [∀ i, TopologicalSpace (G i)] in
/-- Kill arbitrarily many integral coordinates while prescribing one residual value.
This uses perfectness only in the selected residual factor. -/
theorem isolate (i : ι) (s : Finset ι) (hi : i ∉ s) (p : Γ →* S)
    (hp : Function.Surjective p) (hc : commutator S = ⊤)
    (h : ∀ j, i ≠ j → (f j).ker.map p = ⊤) :
    (trivialOn f s).map p = ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [trivialOn] using Subgroup.map_top_of_surjective p hp
  | @insert j s _ ih =>
    rw [Finset.mem_insert,not_or] at hi
    have hn : (trivialOn f s).Normal := Subgroup.normal_iInf_normal fun _ =>
      Subgroup.normal_iInf_normal fun _ => inferInstance
    have he : trivialOn f (insert j s) = (f j).ker ⊓ trivialOn f s := by
      rw [trivialOn,Finset.iInf_insert,trivialOn]
    rw [he]
    apply top_unique
    refine le_trans ?_ (Subgroup.map_mono (Subgroup.commutator_le_inf _ _))
    rw [Subgroup.map_commutator,ih hi.2,h j hi.1,← commutator_def,hc]

omit [TopologicalSpace Γ] [CompactSpace Γ] [∀ i, T2Space (G i)] [∀ i, TopologicalSpace (G i)] in
theorem interpolate (x : ∀ i, G i) (s : Finset ι)
    (h : ∀ i t, i ∉ t → (trivialOn f t).map (f i) = ⊤) :
    ∃ g, ∀ i ∈ s, f i g = x i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨g,hg⟩ := ih
    have hm : x i * (f i g)⁻¹ ∈ (trivialOn f s).map (f i) := by rw [h i s hi]; trivial
    obtain ⟨a,ha,he⟩ := Subgroup.mem_map.mp hm
    refine ⟨a*g,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [map_mul,he,inv_mul_cancel_right]
    · have hj' : a ∈ (f j).ker := Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp ha j) hj
      rw [map_mul,MonoidHom.mem_ker.mp hj',one_mul,hg j hj]

/-- From simple residual quotients to one element solving every integral prescription.
The index set need not be finite or countable. -/
theorem simultaneous [∀ i, IsSimpleGroup (F i)]
    (hf : ∀ i, Continuous (f i)) (hr : ∀ i, IsClosed ((r i).ker : Set (G i)))
    (hl : ∀ i, Lifts (r i)) (hc : ∀ i, ¬ IsMulCommutative (F i))
    (hp : ∀ i, Function.Surjective ((r i).comp (f i)))
    (hd : ∀ i j, i ≠ j → ((r i).comp (f i)).ker ≠ ((r j).comp (f j)).ker)
    (x : ∀ i, G i) : ∃ g, ∀ i, f i g = x i := by
  have ht (i : ι) (s : Finset ι) (hi : i ∉ s) : (trivialOn f s).map (f i) = ⊤ := by
    apply (hl i).projection (hf i) (closed_trivialOn f hf s)
    apply isolate f i s hi _ (hp i) (simple_perfect (hc i))
    intro j hij
    apply flip_projection _ _ (hp i)
    exact (hl j).projection (hf j) ((hr i).preimage (hf i))
      (pair_projection _ _ (hp j) (hp i) (hd j i hij.symm))
  let C (i : ι) := {g | f i g = x i}
  have hclosed (i : ι) : IsClosed (C i) := isClosed_eq (hf i) continuous_const
  obtain ⟨g,_,hg⟩ := isCompact_univ.inter_iInter_nonempty C hclosed (by
    intro s
    obtain ⟨g,hg⟩ := interpolate f x s ht
    exact ⟨g,Set.mem_univ _,Set.mem_iInter₂.mpr hg⟩)
  exact ⟨g,Set.mem_iInter.mp hg⟩

end Adelic
