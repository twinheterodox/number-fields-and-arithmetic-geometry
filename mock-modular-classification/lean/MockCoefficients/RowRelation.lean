module

public import MockCoefficients.RowPowers

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Monodromy
open Polynomial Finset Function
open scoped Classical

variable {Ω : Set (Row × ℂ)} {p q : Row → ℂ[X]} {n : ℕ}

def Relation (Ω : Set (Row × ℂ)) (n : ℕ) (p : Row → ℂ[X]) :=
  (∀ v, (p v).natDegree ≤ n) ∧ (∀ i, Regular fun v => (p v).coeff i) ∧
    ∀ v s, (v,s) ∈ Ω → (p v).eval s = 0

theorem Relation.add (hp : Relation Ω n p) (hq : Relation Ω n q) :
    Relation Ω n (fun v => p v + q v) := by
  refine ⟨fun v => natDegree_add_le_of_degree_le (hp.1 v) (hq.1 v),fun i => ?_,fun v s h => ?_⟩
  · simp only [coeff_add]
    exact (hp.2.1 i).add (hq.2.1 i)
  · rw [eval_add,hp.2.2 v s h,hq.2.2 v s h,add_zero]

theorem Relation.scale (hp : Relation Ω n p) {f : Row → ℂ} (hf : Regular f) :
    Relation Ω n (fun v => C (f v) * p v) := by
  refine ⟨fun v => (natDegree_C_mul_le _ _).trans (hp.1 v),fun i => ?_,fun v s h => ?_⟩
  · simp only [coeff_C_mul]
    exact hf.mul (hp.2.1 i)
  · rw [eval_mul,hp.2.2 v s h,mul_zero]

theorem Relation.eval_at (hp : Relation Ω n p) {u : Row → Row} {f : Row → ℂ}
    (ha : Regular fun v => (u v).1) (hb : Regular fun v => (u v).2) (hf : Regular f) :
    Regular fun v => (p (u v)).eval (f v) := by
  have he (v : Row) := eval_eq_sum_range' (Nat.lt_succ_of_le (hp.1 (u v))) (f v)
  simp only [he]
  exact regular_sum (g := fun i v => (p (u v)).coeff i * f v ^ i)
    (fun i _ => ((hp.2.1 i).comp ha hb).mul (hf.pow i))

def Moves (Ω : Set (Row × ℂ)) (u : Row → Row) (a : Row → ℂ) :=
  (Regular fun v => (u v).1) ∧ (Regular fun v => (u v).2) ∧ Regular a ∧
  ∀ v s, (v,s) ∈ Ω → (u v,s+a v) ∈ Ω

theorem Relation.translate (hp : Relation Ω n p) {u : Row → Row} {a : Row → ℂ}
    (h : Moves Ω u a) : Relation Ω n (fun v => taylor (a v) (p (u v))) := by
  have hb (v : Row) : (taylor (a v) (p (u v))).natDegree ≤ n := by
    rw [natDegree_taylor]
    exact hp.1 _
  refine ⟨hb,regular_coeff hb ?_,fun v s hs => ?_⟩
  · intro t
    simp only [taylor_eval]
    exact hp.eval_at h.1 h.2.1 ((Regular.scalar t).add h.2.2.1)
  · rw [taylor_eval]
    exact hp.2.2 _ _ (h.2.2.2 v s hs)

def leadSet (Ω : Set (Row × ℂ)) (n : ℕ) : Set (Row → ℂ) :=
  {f | ∃ p, Relation Ω n p ∧ ∀ v, (p v).coeff n = f v}

theorem lead_zero (Ω : Set (Row × ℂ)) (n : ℕ) : 0 ∈ leadSet Ω n :=
  ⟨fun _ => 0,⟨by simp,fun i => by simp only [coeff_zero]; exact .scalar 0,
    fun _ _ _ => eval_zero⟩,fun _ => coeff_zero _⟩

theorem lead_add {f g : Row → ℂ} (hf : f ∈ leadSet Ω n) (hg : g ∈ leadSet Ω n) :
    f+g ∈ leadSet Ω n := by
  obtain ⟨p,hp,ep⟩ := hf
  obtain ⟨q,hq,eq⟩ := hg
  exact ⟨_,hp.add hq,fun v => by rw [coeff_add,ep,eq]; rfl⟩

theorem lead_smul (c : ℂ) (f : Row → ℂ) (hf : f ∈ leadSet Ω n) :
    c • f ∈ leadSet Ω n := by
  obtain ⟨p,hp,ep⟩ := hf
  exact ⟨_,hp.scale (.scalar c),fun v => by rw [coeff_C_mul,ep]; rfl⟩

def leads (Ω : Set (Row × ℂ)) (n : ℕ) : Submodule ℂ (Row → ℂ) where
  carrier := leadSet Ω n
  zero_mem' := lead_zero Ω n
  add_mem' := lead_add
  smul_mem' := lead_smul

theorem leads_regular (f : Row → ℂ) (h : f ∈ leads Ω n) : Regular f := by
  obtain ⟨p,hp,ep⟩ := h
  rw [← funext ep]
  exact hp.2.1 n

theorem leads_move {u : Row → Row} {a : Row → ℂ} (h : Moves Ω u a)
    {f : Row → ℂ} (hf : f ∈ leads Ω n) : (fun v => f (u v)) ∈ leads Ω n := by
  obtain ⟨p,hp,ep⟩ := hf
  exact ⟨_,hp.translate h,fun v => by rw [taylor_top (hp.1 _),ep]⟩

theorem taylor_next {b : ℂ[X]} (hb : b.natDegree ≤ n+1) (y : ℂ) :
    (taylor y b).coeff n = b.coeff n + ((n+1 : ℕ) : ℂ) * b.coeff (n+1) * y := by
  have h : (hasseDeriv n b).natDegree < 2 := by
    have he := natDegree_hasseDeriv_le b n
    omega
  rw [taylor_coeff,eval_eq_sum_range' h]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,hasseDeriv_coeff,zero_add,
    Nat.choose_self,Nat.cast_one,one_mul,pow_zero,mul_one,pow_one,Nat.one_add,Nat.choose_succ_self_right]

end Monodromy
end MockCoefficients
