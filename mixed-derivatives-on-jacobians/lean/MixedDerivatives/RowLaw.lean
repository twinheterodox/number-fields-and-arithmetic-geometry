module

public import MixedDerivatives.FamilyLaw

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset

open Jet
variable {R K : Type} [CommRing R] [Field K] {p N l g : ℕ}
    {r : Reduction R K p} {x z : Fin g → R} {s : ℕ → ℕ} {F : Fields R}

variable [CharP K p]
open scoped IsMulCommutative

def component (F : Fields R) (x z : Fin g → R) (a i : ℕ) :=
  traceForm x z a (F.field i ∘ x)

def mixedAt (F : Fields R) (i j : ℕ) (u : R) := (F.field 0)^[i] ((F.field 1)^[j] u)

def rowScale (p N : ℕ) (s : ℕ → ℕ) (j : ℕ) := weights p N s 0 ^ j * weights p N s 1

def rowStep (p N : ℕ) (s : ℕ → ℕ) := back p N 1 s * weights p N s 0

omit [CharP K p] in
theorem reduced_component (r : Reduction R K p) (F : Fields R) (x z : Fin g → R) (a i : ℕ) :
    r.map (component F x z a i) =
      singleForm (r.map ∘ x) (r.map ∘ z) a (r.reduce (F.field i)) := by
  simp only [singleForm,component,traceForm,Function.comp_apply,map_sum,map_mul,map_pow,r.reduce_map]

theorem Model.row_law (m : Model N 1 r x z s F) (j : ℕ) (hj : j < p) :
    r.map (mixedAt F (p*j) (p-1-j) (component F x z (s 2) 1)) =
        - (rowScale p N s j:K) ∧
    r.map (mixedAt F (p*j+p-1) (p-1-j) (component F x z (s 2) 0)) =
        - (rowScale p N s (j+1):K) := by
  let : Fact p.Prime := ⟨m.prime⟩
  have h := m.tower.rows m.prime m.odd m.large _ _ (m.tower.basis 0 (by decide))
    (m.tower.basis 1 le_rfl) (m.positive 0 (by decide)) (m.hol 0 (by decide))
    (m.positive 1 (by decide)) (m.hol 1 le_rfl) (m.next 0 (by decide))
    m.pole m.bound (m.next 1 le_rfl) j hj
  simp only [mixedAt,← r.iterate_map,reduced_component,rowScale,Nat.cast_mul,
    Nat.cast_pow,weights_cast K p N s]
  exact h

theorem Shape.row_units (h : Shape p N 1 s) (j : ℕ) (L : Type) [Field L] [CharP L p] :
    (rowScale p N s j : L) ≠ 0 ∧ (rowStep p N s : L) ≠ 0 := by
  let : Fact p.Prime := ⟨h.prime⟩
  have hx (i : ℕ) (hi : i ≤ 1) : (weights p N s i : L) ≠ 0 := by
    rw [weights_cast L p N s,hwt]
    apply (map_ne_zero_iff _ (RingHom.injective _)).mpr
    have hb : s (i+1) < N := by
      by_cases he : i = 1
      · rw [he];exact h.bound
      have := h.hol (i+1) (by omega)
      omega
    exact coeff_unit _ _ _ _ h.prime h.large hb (h.positive i (by omega)) (h.hol i hi)
      (h.next i hi)
  simp [rowScale,rowStep,hx 0 (by decide),hx 1 le_rfl,h.back_unit L]

variable {O L : Type} [CommRing O] [Field L]

def primitiveRow (p : ℕ) (F : Fields R) (f g' : R) (j : ℕ) :=
  if j = 0 then mixedAt F 0 (p-1) f else mixedAt F (p*j-1) (p-j) g'

theorem Model.primitive_row (m : Model N 1 r x z s F)
    (t : Mark p F O) (q : Reduction O L p)
    (hf : component F x z (s 2) 1 ∈ t.regular) (hg : component F x z (s 2) 0 ∈ t.regular)
    (j : ℕ) (hj : j ≤ p) :
    q.map (t.atPoint (primitiveRow p F (component F x z (s 2) 1)
       (component F x z (s 2) 0) j)) = -(rowScale p N s j:L) := by
  have h (u : R) (a b : ℕ) (hu : u ∈ t.regular)
      (he : r.map (mixedAt F a b u) = -(rowScale p N s j:K)) :
      q.map (t.atPoint (mixedAt F a b u)) = -(rowScale p N s j:L) := by
    have hn := natCast_mem t.regular (rowScale p N s j)
    have hh := t.specializes r q (t.iter_mem 0 a (t.iter_mem 1 b hu))
      (t.regular.neg_mem hn) (by rw [map_neg,map_natCast]; exact he)
    rw [t.at_neg hn,t.at_nat,map_neg,map_natCast] at hh
    exact hh
  cases j with
  | zero =>
    apply h _ _ _ hf
    simpa using (m.row_law 0 m.prime.pos).1
  | succ j =>
    rw [primitiveRow,ite_eq_right (Nat.succ_ne_zero _)]
    apply h _ _ _ hg
    rw [Nat.mul_succ,show p-j.succ=p-1-j by omega]
    exact (m.row_law j hj).2
end MixedDerivatives
