module

public import MixedDerivatives.Commuting
public import MixedDerivatives.ChainBasis

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset

open Jet
variable {R K : Type} [CommRing R] [Field K] {p N l g : ℕ}
    {r : Reduction R K p} {x z : Fin g → R} {s : ℕ → ℕ} {F : Fields R}

variable {O : Type} [CommRing O] {y : Fin g → R}

/-- Composition in the displayed order, from the rightmost field first. -/
def sequence (D : ℕ → Derivation ℤ R R) (n : ℕ → ℕ) : ℕ → R → R
  | 0, u => u
  | j+1, u => sequence D n j ((D j)^[n j] u)

open scoped IsMulCommutative

theorem act_sequence (F : Fields R) (n : ℕ → ℕ) (j : ℕ) (u : R) :
    F.act u (orders F.op (range j) n) = sequence F.field n j u := by
  induction j generalizing u with
  | zero => simp only [sequence,orders,prod_range_zero];rfl
  | succ j ih =>
    unfold orders at *
    rw [prod_range_succ,F.act_mul,F.act_pow,sequence,ih]

theorem sequence_eq (D E : ℕ → Derivation ℤ R R) (n : ℕ → ℕ) (j : ℕ)
    (h : ∀ i < j, D i = E i) (u : R) : sequence D n j u = sequence E n j u := by
  induction j generalizing u with
  | zero => rfl
  | succ j ih =>
    rw [sequence,sequence,h j (by omega),ih (fun i hi => h i (by omega))]

namespace Germ
variable (t : Germ p N x y O)

open Classical in
def specialize (u : R) : O := if h : u ∈ t.U then t.val ⟨u,h⟩ else 0

variable [IsDomain R] [CharZero R]

theorem make_fields (hs : N = 2*g+1) (hp : p.Prime)
    (hz : ∀ i, z i * y i = 1) (D : ℕ → Derivation ℤ R R)
    (hd : ∀ i ≤ l, dualAt N (s i) x z (D i))
    (hc : ∀ i ≤ l, ∀ u ∈ t.B, D i u = 0) :
    ∃ F : Fields R, ∃ a : Mark p F O, (∀ i ≤ l, F.field i = D i) ∧
      a.regular = t.U ∧ a.atPoint = t.specialize := by
  let E := fun i => D (min i l)
  let u := fun i => s (min i l)
  have hd' : ∀ i, dualAt N (u i) x z (E i) := fun _ => hd _ (min_le_right _ _)
  have hc' : ∀ i, ∀ b ∈ t.B, E i b = 0 := fun _ => hc _ (min_le_right _ _)
  let F := t.frame hs hz E hd' hc'
  let a := t.mark (F:=F) hp hs hz hd' hc'
  refine ⟨F,a,fun i hi => ?_,rfl,rfl⟩
  exact congrArg D (min_eq_left hi)

omit [CharZero R] [IsDomain R] in
theorem component_regular {a : ℕ} (D : Derivation ℤ R R) (hs : N = 2*g+1)
    (hd : dualAt N a x z D) (i : ℕ) :
    traceForm x z i (D ∘ x) ∈ t.U := by
  have h := dual_mem D hs hd t.abscissas t.distinct
  apply t.U.sum_mem
  intro j _
  rw [Function.comp_apply,mul_right_comm]
  exact t.U.mul_mem (h j) (t.U.pow_mem (t.abscissas j) _)
end Germ
end MixedDerivatives
