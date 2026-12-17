module

public import MockCoefficients.RowDense

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Monodromy
open Polynomial Finset Function
open scoped Classical

open Arcs Jet CongruenceSubgroup
open OAI.NumberTheory.Transcendence.MumfordTate.CForms
open scoped Matrix MatrixGroups Modular ModularForm

variable {M r : ℕ} {Γ : Subgroup Change} {A : Change → TensorIndex r → ℂ}

def vec (v : Row) : Eichler.Row := ![v.1,v.2]

def shift (x : TensorIndex r → ℂ) (v : Row) := Eichler.eval (vec v) x

theorem regular_prod {ι : Type} {s : Finset ι} {f : ι → Row → ℂ}
    (h : ∀ i ∈ s, Regular (f i)) : Regular (fun v => ∏ i ∈ s, f i v) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact .scalar 1
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem regular_vec (i : Fin 2) : Regular fun v => vec v i := by
  fin_cases i
  · exact .fst
  · exact .snd

theorem regular_shift (x : TensorIndex r → ℂ) : Regular (shift x) := by
  apply regular_sum (g := fun b v => Eichler.tensor (vec v) b * x b)
  intro b _
  apply Regular.mul _ (.scalar _)
  exact regular_prod (f := fun i v => vec v (b i)) (fun i _ => regular_vec (b i))

theorem shift_ray (x : TensorIndex r → ℂ) (v : Row) (t : ℂ) :
    shift x (ray t v) = t ^ r * shift x v := by
  have he (i : Fin 2) : vec (ray t v) i = t * vec v i := by fin_cases i <;> rfl
  simp only [shift,Eichler.eval,Eichler.tensor,he,prod_mul_distrib,prod_const,card_univ,
    Fintype.card_fin,mul_sum,mul_assoc]

theorem shift_bottom (x : TensorIndex r → ℂ) (g : Change) :
    shift x (bottom g) = tensorAction g x (fun _ => 1) := by
  have he (i : Fin 2) : vec (bottom g) i = g 1 i := by fin_cases i <;> rfl
  simp only [shift,Eichler.eval,Eichler.tensor,tensorAction,Eichler.rep,he]

theorem track_move (h : tensorCocycle Γ A) {g : Change} (hg : g ∈ Γ) :
    Moves (track Γ A) (act g) (shift (A g)) := by
  refine ⟨(Regular.fst.mul (.scalar _)).add (Regular.snd.mul (.scalar _)),
    (Regular.fst.mul (.scalar _)).add (Regular.snd.mul (.scalar _)),regular_shift _,?_⟩
  rintro v s ⟨δ,hδ,he⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact ⟨δ*g,Γ.mul_mem hδ hg,by rw [bottom_mul,h δ hδ g hg,Pi.add_apply,shift_bottom]⟩

theorem track_correction [NeZero M] (hΓ : Gamma M ≤ Γ) (h : tensorCocycle Γ A)
    {n : ℕ} (hn : ¬ LeastStep (track Γ A) n) :
    ∃ Q, SlopePoly Q r ∧ (∀ v t, Q (ray t v) = Q v * t ^ r) ∧
      ∀ g ∈ Γ, ∀ v, Q v - Q (act g v) = shift (A g) v := by
  have hu (k : ℕ) : ∃ a, Moves (track Γ A) (fun v => (v.1,v.2+samples M k*v.1)) a :=
    ⟨shift (A (up M k)),by rw [← act_up]; exact track_move h (hΓ (up_mem M k))⟩
  have hd (k : ℕ) : ∃ a, Moves (track Γ A) (fun v => (v.1+samples M k*v.2,v.2)) a :=
    ⟨shift (A (down M k)),by rw [← act_down]; exact track_move h (hΓ (down_mem M k))⟩
  obtain ⟨R,hR,hc⟩ := orbit_correction (dense_track hΓ) hn (distinct_samples M) hu hd
  obtain ⟨p,hp,ep⟩ := hR.radial
  refine ⟨_,ep r,fun v t => hp.scale v t r,fun g hg => ?_⟩
  exact hp.subtract (act_ray g) (shift_ray (A g))
    (hc _ _ (track_move h hg) (act_surjective g))

end Monodromy
end MockCoefficients
