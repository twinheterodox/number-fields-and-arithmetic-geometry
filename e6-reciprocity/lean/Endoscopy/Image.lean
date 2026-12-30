module

public import Endoscopy.Primes

@[expose] public section
noncomputable section
namespace Endoscopy

/-- Normal forms from the ray exact sequence, before proving
that the chosen lift has order nine. -/
structure Ray (q : ℕ) where
  Γ : Type
  E : Type
  [cg : Group Γ]
  [ce : Group E]
  gal : GQ →* Γ
  onto : Function.Surjective gal
  frob : ℕ → GQ
  inertia : ℕ → Set GQ
  localLaw : ∀ p, (∃ g ∈ inertia p, gal g ≠ 1) ↔ p = q ∨ p = 37
  u : Γ
  w : Γ
  kernel : u^19 = 1
  quotient : ∃ i : ℕ, w^9 = u^i
  move : w * u = u^4 * w
  forms : (Fin 19 × Fin 9) ≃ Γ
  expansion : ∀ a i, forms (a,i) = u^a.val * w^i.val
  project : Γ →* E
  root : project u ≠ 1
  torus : Set E
  regular : ∀ x, x * project u = project u * x → x ∈ torus
  torsion : {x ∈ torus | x^3 = 1}.Finite
  phi : ∀ x ∈ torus, x * (project w^3 * x * (project w^3)⁻¹) *
    (project w^6 * x * (project w^6)⁻¹) = 1

attribute [instance] Ray.cg Ray.ce
namespace Ray
variable {q : ℕ} (r : Ray q)

def r6 := r.project.comp r.gal

def centralizer : Set r.E :=
  {x | ∀ g, x * r.r6 g = r.r6 g * x}

def Image : Prop :=
  r.w^9 = 1 ∧ Function.Injective r.project ∧ (Set.range r.r6).ncard = 171 ∧
    r.centralizer.Finite ∧
    ∀ p, (∃ g ∈ r.inertia p, r.r6 g ≠ 1) ↔ p = q ∨ p = 37

private theorem shift {G : Type} [Group G] (w u : G) (h : w * u = u^4 * w) (i : ℕ) :
    w * u^i = (u^i)^4 * w := by
  rw [← pow_mul,mul_comm,pow_mul]
  exact (SemiconjBy.pow_right (show SemiconjBy w u (u^4) from h) i)

theorem ninth : r.w^9 = 1 := by
  obtain ⟨i,hi⟩ := r.quotient
  have e := shift r.w r.u r.move i
  rw [← hi,← pow_succ',pow_succ] at e
  have h3 : (r.w^9)^3 = 1 := by
    have t := mul_right_cancel e
    rw [show (4:ℕ) = 1+3 from rfl,pow_add,pow_one] at t
    exact (mul_left_cancel ((mul_one _).trans t)).symm
  have h19 : (r.w^9)^19 = 1 := by rw [hi,← pow_mul,mul_comm,pow_mul,r.kernel,one_pow]
  rw [show r.w^9 = (r.w^9)^19 from by rw [show 19 = 3*6+1 from rfl,pow_succ (r.w^9) (3*6),pow_mul (r.w^9),h3,one_pow,one_mul]]
  exact h19

theorem faithful : Function.Injective r.project := by
  let x := r.project r.u
  let y := r.project r.w
  have hx : orderOf x = 19 := by
    have p : Nat.Prime 19 := by decide
    have h19 : x^19 = 1 := by rw [← map_pow,r.kernel,map_one]
    exact (p.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one h19)).resolve_left
      (fun e => r.root (orderOf_eq_one_iff.mp e))
  have hy : y * x = x^4 * y := by
    dsimp [x,y]
    rw [← map_mul,r.move,map_mul,map_pow]
  have act (i : ℕ) : y^i * x = x^(4^i) * y^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ' y, mul_assoc,ih,← mul_assoc,shift y x hy,← pow_mul,pow_succ 4, mul_assoc]
  apply (injective_iff_map_eq_one r.project).mpr
  intro g h
  obtain ⟨⟨a,i⟩,rfl⟩ := r.forms.surjective g
  rw [r.expansion,map_mul,map_pow,map_pow] at h
  change x ^ a.val * y ^ i.val = 1 at h
  have fix : x^(4^i.val) = x := by
    have he := act i.val
    rw [show y ^ i.val = (x^a.val)⁻¹ from eq_inv_of_mul_eq_one_right h] at he
    have c := (Commute.refl x).pow_left a.val
    exact mul_right_cancel (he.symm.trans c.inv_left.eq)
  have hd : 19 ∣ 4^i.val-1 := by
    rw [← hx]
    apply orderOf_dvd_of_pow_eq_one
    have hp : 0 < 4^i.val := by positivity
    apply mul_right_cancel (b := x)
    rw [← pow_succ,Nat.sub_add_cancel hp,fix,one_mul]
  have ii : i.val = 0 := (show ∀ k : Fin 9, 19 ∣ 4^k.val-1 → k.val = 0 by decide) i hd
  rw [ii,pow_zero,mul_one] at h
  have ha := orderOf_dvd_of_pow_eq_one h
  rw [hx] at ha
  rw [r.expansion,ii,show a.val = 0 by omega,pow_zero,pow_zero,one_mul]

theorem image : r.Image := by
  have inj := r.faithful
  refine ⟨r.ninth,inj,?_,?_,?_⟩
  · have hr : Set.range r.r6 = Set.range (r.project ∘ r.forms) := by
      change Set.range (r.project ∘ r.gal) = _
      rw [Set.range_comp,Set.range_comp,r.onto.range_eq,r.forms.surjective.range_eq]
    rw [hr,Set.ncard_range_of_injective (inj.comp r.forms.injective),Nat.card_eq_fintype_card]
    simp
  · refine r.torsion.subset ?_
    intro x h
    have hc (z : r.Γ) : Commute (r.project z) x := by
      obtain ⟨g,rfl⟩ := r.onto z
      exact (h g).symm
    have ht := r.regular x (hc r.u).symm.eq
    have t := r.phi x ht
    rw [((hc r.w).pow_left 3).eq,((hc r.w).pow_left 6).eq,
      mul_inv_cancel_right,mul_inv_cancel_right,← sq,← pow_succ] at t
    exact ⟨ht,t⟩
  · intro p
    rw [← r.localLaw]
    have e (g : GQ) : r.r6 g = 1 ↔ r.gal g = 1 := by
      change r.project (r.gal g) = 1 ↔ _
      rw [← map_one r.project]
      exact inj.eq_iff
    simp only [ne_eq,e]

end Ray
end Endoscopy
