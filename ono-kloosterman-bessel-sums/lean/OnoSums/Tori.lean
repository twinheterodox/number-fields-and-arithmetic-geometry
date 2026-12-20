module

public import OnoSums.SimpleFactors

@[expose] public section
noncomputable section
namespace OnoSums

variable {Γ H Δ : Type} [Group Γ]
    (q : H → Γ →* ℂˣ) (hq : ∀ i, Function.Surjective (q i))
    (chi : H → Δ → Bool) (distinct : Function.Injective chi)
    (action : Δ → Γ → Γ)

def signs :=
  ∀ d g i, q i (action d g) = if chi i d then (q i g)⁻¹ else q i g

theorem square_root (x : ℂˣ) : ∃ y : ℂˣ, y*y = x := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (x : ℂ) zero_lt_two
  have hn : z ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : 2 ≠ 0)] at hz
    exact x.ne_zero hz.symm
  exact ⟨Units.mk0 z hn,Units.ext (show z*z = (x : ℂ) by rwa [← sq])⟩

variable (hs : signs q chi action)
include hq distinct hs

/-- Kill one other component at a time. No independence of the quadratic
characters in the character group is needed. -/
theorem isolate_torus (i : H) (s : Finset H) (hi : i ∉ s) (x : ℂˣ) :
    ∃ g, q i g = x ∧ ∀ j ∈ s, q j g = 1 := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    obtain ⟨g,hg⟩ := hq i x
    exact ⟨g,hg,by simp⟩
  | @insert j s _ ih =>
    rw [Finset.mem_insert,not_or] at hi
    obtain ⟨d,hd⟩ := Function.ne_iff.mp (distinct.ne hi.1)
    obtain ⟨y,rfl⟩ := square_root x
    obtain ⟨g,hg,hr⟩ := ih hi.2 y
    unfold signs at hs
    let a := if chi i d then (action d g)⁻¹ else action d g
    have he : q i a = y := by
      unfold a
      split <;> rename_i h <;> simp [h,hs,hg]
    have hj : q j a = (q j g)⁻¹ := by
      cases fi : chi i d <;> cases fj : chi j d <;> simp [a,fi,fj,hs] at hd ⊢
    refine ⟨g*a,by rw [map_mul,hg,he],?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · rw [map_mul,hj,mul_inv_cancel]
    · have hz := hr k hk
      unfold a
      split <;> simp [hs,hz]

theorem torus_product (s : Finset H) (x : H → ℂˣ) : ∃ g, ∀ i ∈ s, q i g = x i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨g,hg⟩ := ih
    obtain ⟨a,ha,he⟩ := isolate_torus q hq chi distinct action hs i s hi (x i * (q i g)⁻¹)
    refine ⟨a*g,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [map_mul,ha,inv_mul_cancel_right]
    · rw [map_mul,he j hj,one_mul,hg j hj]

abbrev PSLtwo := Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ

theorem mixed_product {U : Type} [Fintype U] [Fintype H]
    (p : U → Γ →* PSLtwo) (hp : ∀ i, Function.Surjective (p i))
    (hn : ∀ i j, i ≠ j → ∀ e : PSLtwo ≃* PSLtwo, ¬ ∀ g, p i g = e (p j g))
    (x : U → PSLtwo) (y : H → ℂˣ) :
    ∃ g, (∀ i, p i g = x i) ∧ ∀ k, q k g = y k := by
  have hc : ∃ a : ℂ, a ≠ 0 ∧ a ^ 2 ≠ 1 := ⟨2,by norm_num,by norm_num⟩
  let : IsSimpleGroup PSLtwo := Matrix.ProjectiveSpecialLinearGroup.rank_two_simple' hc
  obtain ⟨a,ha⟩ := torus_product q hq chi distinct action hs Finset.univ y
  obtain ⟨g,hg,he⟩ := simple_product p hp hn (SL2Simple.PSL_commutator_eq_top hc)
    Finset.univ (fun i => x i * (p i a)⁻¹)
  refine ⟨g*a,fun i => ?_,fun k => ?_⟩
  · rw [map_mul,he i (Finset.mem_univ i),inv_mul_cancel_right]
  · have ht : q k g = 1 := Group.Abelianization.commutator_le_ker (q k) hg
    rw [map_mul,ht,one_mul,ha k (Finset.mem_univ k)]

end OnoSums
