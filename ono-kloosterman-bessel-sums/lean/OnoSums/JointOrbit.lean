module

public import OnoSums.Tori

@[expose] public section
noncomputable section
namespace OnoSums

abbrev SLtwo := Matrix.SpecialLinearGroup (Fin 2) ℂ

theorem to_SL (g : Mat 2) (hg : g.det ≠ 0) :
    ∃ a : SLtwo, ∃ c : ℂ, c ≠ 0 ∧ a.val = c • g := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (g.det)⁻¹ zero_lt_two
  have hc : z ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : 2 ≠ 0)] at hz
    exact inv_ne_zero hg hz.symm
  refine ⟨⟨z • g,?_⟩,z,hc,rfl⟩
  rw [Matrix.det_smul,Fintype.card_fin,hz,inv_mul_cancel₀ hg]

def axis (t : ℂˣ) : Mat 2 := !![1, 0; 0, (t : ℂ)]

theorem to_axis (g : Mat 2) (hg : g.det ≠ 0) (hd : g 0 1 = 0 ∧ g 1 0 = 0) :
    ∃ a : ℂˣ, ∃ c : ℂ, c ≠ 0 ∧ axis a = c • g := by
  rw [Matrix.det_fin_two,hd.1,zero_mul,sub_zero] at hg
  obtain ⟨h,h'⟩ := mul_ne_zero_iff.mp hg
  refine ⟨Units.mk0 (g 1 1 / g 0 0) (div_ne_zero h' h),_,inv_ne_zero h,?_⟩
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [axis,hd.1,hd.2,inv_mul_cancel₀ h,div_eq_mul_inv,mul_comm]

variable {Γ U H Δ : Type} [Group Γ] [Fintype U] [Fintype H]
    (p : U → Γ →* PSLtwo) (q : H → Γ →* ℂˣ)
    (G : Set (U ⊕ H → Mat 2))

/-- Projective coordinates of a simultaneous group element. -/
def lifts :=
  ∀ g : Γ, ∃ M ∈ G,
    (∀ i (a : SLtwo), (QuotientGroup.mk a : PSLtwo) = p i g →
      ∃ c : ℂ, c ≠ 0 ∧ M (.inl i) = c • a.val) ∧
    (∀ k, ∃ c : ℂ, c ≠ 0 ∧ M (.inr k) = c • axis (q k g))

theorem projective_image (hp : ∀ i, Function.Surjective (p i))
    (hn : ∀ i j, i ≠ j → ∀ e : PSLtwo ≃* PSLtwo, ¬ ∀ g, p i g = e (p j g))
    (hq : ∀ k, Function.Surjective (q k)) (chi : H → Δ → Bool) (hd : Function.Injective chi)
    (action : Δ → Γ → Γ) (ha : signs q chi action) (hl : lifts p q G) :
    projectiveProduct G := by
  intro M hM hD
  choose a c hc he using fun i => to_SL (M (.inl i)) (hM _)
  choose b d hd' he' using fun k => to_axis (M (.inr k)) (hM _) (hD k)
  obtain ⟨g,hg,hb⟩ := mixed_product q hq chi hd action ha p hp hn
    (fun i => QuotientGroup.mk (a i)) b
  obtain ⟨X,hX,hu,ht⟩ := hl g
  refine ⟨X,hX,?_⟩
  rintro (i|k)
  · obtain ⟨s,hs,hf⟩ := hu i (a i) (hg i).symm
    exact ⟨s*c i,mul_ne_zero hs (hc i),by rw [hf,he,mul_smul]⟩
  · obtain ⟨s,hs,hf⟩ := ht k
    exact ⟨s*d k,mul_ne_zero hs (hd' k),by rw [hf,hb,he',mul_smul]⟩

end OnoSums
