module

public import PeriodDimension.Curves

@[expose] public section
noncomputable section
namespace PeriodDimension

/-- The Artin conductor is one and the determinant is unramified.
The fixed-space conditions use only codimensions zero and at most one. -/
structure Conductor where
  inertia : Set (Square 2)
  cod : ℕ
  swan : ℕ
  exponent : cod + swan = 1
  det : ∀ g ∈ inertia, g.det = 1
  tame : (∀ g ∈ inertia, g = 1) → cod = 0 ∧ swan = 0
  fixed : cod ≤ 1 → ∃ v : Plane, v ≠ 0 ∧ ∀ g ∈ inertia, g.mulVec v = v

theorem Conductor.unipotent (C : Conductor) :
    ∃ g ∈ C.inertia, g ≠ 1 ∧ (g-1)*(g-1) = 0 := by
  have hx := C.exponent
  have hn : ¬ ∀ g ∈ C.inertia, g = 1 := by
    intro ht
    obtain ⟨he,hs⟩ := C.tame ht
    omega
  push Not at hn
  obtain ⟨g,hg,hn⟩ := hn
  obtain ⟨v,hv,hf⟩ := C.fixed (by omega)
  have h1 := C.det g hg
  have h2 : (g - 1).det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨v,hv,by rw [Matrix.sub_mulVec,Matrix.one_mulVec,hf g hg,sub_self]⟩
  simp only [Matrix.det_fin_two,Matrix.sub_apply,Matrix.one_apply, ite_true,
    show (0:Fin 2) ≠ 1 from by decide,show (1:Fin 2) ≠ 0 from by decide, ite_false] at h1 h2
  have tr : g 0 0 + g 1 1 - 2 = 0 := by linear_combination h1 - h2
  refine ⟨g,hg,hn,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (g 0 0 - 1) * tr - h2
  · linear_combination g 0 1 * tr
  · linear_combination g 1 0 * tr
  · linear_combination (g 1 1 - 1) * tr - h2

theorem unipotent_pow {g : Square 2} (hu : (g-1)*(g-1) = 0) (n : ℕ) : g^n - 1 = (n : ℂ) • (g-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (g-1)*g = g-1 := by
      rw [mul_sub,mul_one] at hu
      exact sub_eq_zero.mp hu
    rw [pow_succ,← sub_add_cancel (g^n) 1,ih, add_mul,one_mul,smul_mul_assoc,e,
      Nat.cast_succ,add_smul,one_smul,add_sub_assoc]

def splits (g : Square 2) : Prop :=
  ∃ (n : ℕ) (a b : Square 2) (w : Plane),
    0 < n ∧ a*b = 1 ∧ b*a = 1 ∧ g^n = a * Matrix.diagonal w * b

theorem no_split {g : Square 2} (hn : g ≠ 1) (hu : (g-1)*(g-1) = 0) : ¬ splits g := by
  have pow := unipotent_pow hu
  rintro ⟨n,a,b,w,hp,hab,hba,he⟩
  let d := Matrix.diagonal w - (1:Square 2)
  have h : g^n-1 = a*d*b := by rw [he]; simp [d,mul_sub,sub_mul,hab]
  have hz : (g^n-1)*(g^n-1) = 0 := by
    rw [pow,smul_mul_assoc,mul_smul_comm,hu,smul_zero,smul_zero]
  have eq : b*(g^n-1)*a = d := by rw [h,← mul_assoc,← mul_assoc,hba,one_mul,mul_assoc,hba,mul_one]
  have nil : d*d = 0 := by
    rw [← eq,mul_assoc,← mul_assoc a,← mul_assoc a,hab,one_mul,← mul_assoc,
      mul_assoc b,hz,mul_zero,zero_mul]
  have ed : d = 0 := by
    ext i j
    by_cases hij : i = j
    · subst j
      have t := congrArg (fun M : Square 2 => M i i) nil
      fin_cases i <;> simp [d,Matrix.mul_apply,Fin.sum_univ_two] at t ⊢ <;> grind
    · simp [d,hij]
  rw [ed,mul_zero,zero_mul,pow] at h
  exact hn (sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left (by exact_mod_cast hp.ne')))

theorem not_scalar {N : Square 2} (hn : N ≠ 0) (hu : N*N = 0) :
    N 0 0 ≠ N 1 1 ∨ N 0 1 ≠ 0 ∨ N 1 0 ≠ 0 := by
  by_contra! h
  have hh := congrArg (fun M : Square 2 => M 0 0) hu
  simp [Matrix.mul_apply,Fin.sum_univ_two,h.2.1] at hh
  apply hn
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h.2.1,h.2.2,← h.1,hh]

/-- The polynomial equations of the projected algebraic group are
restricted to the line (1+tN,1) on the new and earlier blocks. The
differential of the projection is surjective in characteristic zero. -/
def Tangent.inertiaLift {m p r : ℕ} (T : Tangent m p r) (C : Conductor) : Prop :=
  ∀ N : Square 2, ∃ equations : Set (Polynomial ℂ),
    (∀ (n : ℕ) (g : Square 2), g ∈ C.inertia → g^n - 1 = (n : ℂ) • N →
      ∀ f ∈ equations, Polynomial.eval (n:ℂ) f = 0) ∧
    ((∀ t, ∀ f ∈ equations, Polynomial.eval t f = 0) → T.supported N)

def Tangent.full {m p r : ℕ} (T : Tangent m p r) : Prop :=
  ∀ a : Square 2, a.trace = 0 → T.projects a

variable {m p r : ℕ} {T : Tangent m p r}

theorem Tangent.full.roots (h : T.full) : T.projects E ∧ T.projects F :=
  ⟨h E (by simp [E,Matrix.trace,Fin.sum_univ_two]),h F (by simp [F,Matrix.trace,Fin.sum_univ_two])⟩

theorem Tangent.fresh (C : Conductor) (hl : T.inertiaLift C)
    (large : (∀ g ∈ C.inertia, splits g) ∨ T.full) :
    T.projects E ∧ T.projects F ∧ T.separate := by
  obtain ⟨g,hg,hn,hu⟩ := C.unipotent
  obtain ⟨he,hf⟩ := (large.resolve_left (fun h => no_split hn hu (h g hg))).roots
  obtain ⟨eqs,hq,hs⟩ := hl (g-1)
  refine ⟨he,hf,g-1,hs ?_,not_scalar (sub_ne_zero.mpr hn) hu⟩
  intro t f h
  have hzero := f.eq_zero_of_infinite_isRoot (Set.infinite_range_of_injective
    (Nat.cast_injective (R:=ℂ)) |>.mono ?_)
  · simp [hzero]
  rintro _ ⟨n,rfl⟩
  exact hq n g hg (unipotent_pow hu n) f h

end PeriodDimension
