module

public import MockCoefficients.BolObstruction

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Jet
open Complex Projection Filter Function
open scoped ComplexConjugate Topology ContDiff Classical

open UpperHalfPlane hiding I
open Arcs Coordinates Finset
open scoped Modular ModularForm

variable {M r q w d : ℕ} {F G : ℂ → ℂ} {z : ℂ}

open Polynomial

theorem holo_shadow (r : ℕ) (h : ∀ u ∈ upper, DifferentiableAt ℂ F u) :
    WithShadow r F 0 := by
  have hh : DifferentiableOn ℂ F upper := fun u hu => (h u hu).differentiableWithinAt
  refine ⟨fun u hu => (hh.analyticAt (upper_open.mem_nhds hu)).contDiffAt.restrict_scalars ℝ,
    fun _ _ => differentiableAt_const _,fun u hu => ?_⟩
  rw [xi_db,db_holo (h u hu),map_zero,mul_zero]
  rfl

theorem section_diagonal (F : ℂ → ℂ) (r : ℕ) (z : ℂ) : sectionAt F r z z = F z := by
  unfold sectionAt
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
  · simp [term,mono]
  · intro j _ hj
    simp [term,mono,zero_pow hj]

theorem section_diffOn (h : WithShadow r F G) (X : ℂ) :
    DifferentiableOn ℝ (sectionAt F r X) upper := by
  intro u hu
  exact (DifferentiableAt.fun_sum fun j _ => term_smooth (h.smooth u hu) X j).differentiableWithinAt

def bolForm (r : ℕ) (H : ℂ → ℂ) (X z v : ℂ) :=
  (scale^(r+1) / r.factorial * H z * (X-z)^r) * v

theorem holo_section (h : WithShadow r F 0) (hz : z ∈ upper) (X v : ℂ) :
    fderiv ℝ (sectionAt F r X) z v = bolForm r (bol r F) X z v := by
  rw [h.exact_differential hz]
  simp [bolForm]

/-- A polynomial-valued primitive of the Bol differential on the open
upper half-plane differs from the Taylor section by a fixed polynomial. -/
theorem primitive_difference (h : WithShadow r F 0) {S : ℂ → ℂ → ℂ}
    (hp : ∀ u ∈ upper, ∃ p : ℂ[X], p.natDegree ≤ r ∧ ∀ x, S x u = p.eval x)
    (hd : ∀ x, DifferentiableOn ℝ (S x) upper)
    (he : ∀ x, ∀ u ∈ upper, ∀ v, fderiv ℝ (S x) u v = bolForm r (bol r F) x u v) :
    ∃ p : ℂ[X], p.natDegree ≤ r ∧ ∀ u ∈ upper, S u u = F u + p.eval u := by
  have hi : I ∈ upper := by change 0 < I.im; simp
  obtain ⟨q,hq,eq⟩ := hp I hi
  refine ⟨q - approx F r I, (natDegree_sub_le _ _).trans (max_le hq (approx_degree _ _ _)),?_⟩
  intro u hu
  have hs : IsPreconnected upper := (convex_halfSpace_im_gt 0).isPreconnected
  obtain ⟨a,ha⟩ := upper_open.exists_eq_add_of_fderiv_eq hs (hd u) (section_diffOn h u)
    (fun t ht => ContinuousLinearMap.ext fun v => (he u t ht v).trans (holo_section h ht u v).symm)
  have hi' : S u I = sectionAt F r u I + a := ha hi
  rw [eval_sub,← eq,approx_eval,hi',add_sub_cancel_left,← section_diagonal F r u]
  exact ha hu

theorem bol_difference (hf : WithShadow r F 0) (hg : WithShadow r G 0)
    (he : ∀ u ∈ upper, bol r G u = bol r F u) :
    ∃ p : ℂ[X], p.natDegree ≤ r ∧ ∀ u ∈ upper, G u = F u + p.eval u := by
  obtain ⟨p,hp,ha⟩ := primitive_difference hf (S := sectionAt G r)
    (fun u _ => ⟨approx G r u,approx_degree _ _ _,fun x => (approx_eval G r u x).symm⟩)
    (section_diffOn hg) (fun x u hu v => by rw [holo_section hg hu,bolForm,bolForm,he _ hu])
  exact ⟨p,hp,fun u hu => (section_diagonal G r u).symm.trans (ha u hu)⟩

theorem periodic_polynomial {p : ℂ[X]} {t : ℝ} (ht : 0 < t)
    (he : ∀ u ∈ upper, p.eval (u+t) = p.eval u) : p = C (p.eval I) := by
  let a : ℕ → ℂ := fun n => I + n * (t:ℂ)
  have hi : Injective a := by
    intro m n h
    have hn : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    exact_mod_cast mul_right_cancel₀ hn (add_left_cancel (show I + m*(t:ℂ) = I + n*(t:ℂ) from h))
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨n,rfl⟩
  change p.eval (a n) = (C (p.eval I)).eval (a n)
  rw [eval_C]
  induction n with
  | zero => simp [a]
  | succ n ih =>
    rw [show a (n+1) = a n + t by simp [a,add_mul,add_assoc],he _ _,ih]
    change 0 < (I + n * (t:ℂ)).im
    simp

end Jet
end MockCoefficients
