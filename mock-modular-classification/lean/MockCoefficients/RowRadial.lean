module

public import MockCoefficients.RowCurves

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Monodromy
open Polynomial Finset Function
open scoped Classical

variable {f g : Row → ℂ} {r : ℕ}

def ray (t : ℂ) (v : Row) : Row := (t*v.1,t*v.2)

def Radial (f : Row → ℂ) (p : Row → ℂ[X]) :=
  ∀ v t, (p v).eval t = f (ray t v)

def SlopePoly (f : Row → ℂ) (r : ℕ) :=
  ∃ a : ℂ[X], a.natDegree ≤ r ∧ ∀ x, f (1,-x) = a.eval x

theorem SlopePoly.add (hf : SlopePoly f r) (hg : SlopePoly g r) :
    SlopePoly (fun v => f v + g v) r := by
  obtain ⟨a,ha,ea⟩ := hf
  obtain ⟨b,hb,eb⟩ := hg
  exact ⟨a+b,natDegree_add_le_of_degree_le ha hb,fun x => by dsimp only; rw [eval_add,ea,eb]⟩

theorem SlopePoly.mul {i j : ℕ} (hf : SlopePoly f i) (hg : SlopePoly g j) (he : i+j=r) :
    SlopePoly (fun v => f v * g v) r := by
  obtain ⟨a,ha,ea⟩ := hf
  obtain ⟨b,hb,eb⟩ := hg
  exact ⟨a*b,(natDegree_mul_le_of_le ha hb).trans_eq he,fun x => by dsimp only; rw [eval_mul,ea,eb]⟩

theorem slope_sum {ι : Type} {s : Finset ι} {u : ι → Row → ℂ}
    (h : ∀ i ∈ s, SlopePoly (u i) r) : SlopePoly (fun v => ∑ i ∈ s, u i v) r := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp,fun x => by simp⟩
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem slope_linear (hf : SlopePoly f 1) (i : ℕ) :
    SlopePoly (fun v => (C (f v) * X : ℂ[X]).coeff i) i := by
  by_cases hi : i = 1
  · subst i
    simpa using hf
  · exact ⟨0,by simp,fun x => by simp [coeff_C_mul,coeff_X,Ne.symm hi]⟩

theorem Regular.radial (hf : Regular f) :
    ∃ p, Radial f p ∧ ∀ i, SlopePoly (fun v => (p v).coeff i) i := by
  induction hf with
  | scalar c =>
    exact ⟨fun _ => C c,fun _ _ => eval_C,fun i => ⟨C ((C c).coeff i),by simp,fun _ => eval_C.symm⟩⟩
  | fst =>
    exact ⟨fun v => C v.1 * X,fun v t => by rw [eval_mul,eval_C,eval_X,mul_comm]; rfl,
      slope_linear (f := Prod.fst) ⟨1,by simp,fun x => by simp⟩⟩
  | snd =>
    exact ⟨fun v => C v.2 * X,fun v t => by rw [eval_mul,eval_C,eval_X,mul_comm]; rfl,
      slope_linear (f := Prod.snd) ⟨-X,by simp,fun x => by simp⟩⟩
  | add _ _ ih ig =>
    obtain ⟨a,ha,ea⟩ := ih
    obtain ⟨b,hb,eb⟩ := ig
    refine ⟨fun v => a v + b v,fun v t => by rw [eval_add,ha v,hb v],?_⟩
    intro i
    simp only [coeff_add]
    exact (ea i).add (eb i)
  | mul _ _ ih ig =>
    obtain ⟨a,ha,ea⟩ := ih
    obtain ⟨b,hb,eb⟩ := ig
    refine ⟨fun v => a v * b v,fun v t => by rw [eval_mul,ha v,hb v],?_⟩
    intro i
    simp only [coeff_mul]
    exact slope_sum (u := fun j v => (a v).coeff j.1 * (b v).coeff j.2)
      (fun j hj => (ea j.1).mul (eb j.2) (Finset.mem_antidiagonal.mp hj))

end Monodromy
end MockCoefficients
