module

public import MixedDerivatives.Derivatives

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset

open Jet
variable {R K : Type} [CommRing R] [Field K] {p N l g : ℕ}
    {r : Reduction R K p} {x z : Fin g → R} {s : ℕ → ℕ} {F : Fields R}

variable [CharP K p]
open scoped IsMulCommutative

def integralForm (N : ℕ) (x z : Fin g → R) (d : ℕ → R) (v : R)
    (D : Derivation ℤ R R) : R :=
  (∑ j ∈ Ico 1 N, d j * traceForm x z j (D ∘ x)) + D v

omit [CharP K p] in
theorem reduce_form (r : Reduction R K p) (N : ℕ) (x z : Fin g → R) (d : ℕ → R) (v : R)
    (D : Derivation ℤ R R) :
    r.map (integralForm N x z d v D) = contraction N (r.map ∘ x) (r.map ∘ z)
      (r.map ∘ d) (r.map v) (r.reduce D) := by
  simp only [integralForm,contraction,traceForm,map_sum,map_add,map_pow,map_mul,
    Function.comp_apply,r.reduce_map]

omit [CharP K p] in
theorem Fields.reduce_act (F : Fields R) (r : Reduction R K p) {a b : R}
    (he : r.map a = r.map b) (u : F.ops) : r.map (F.act a u) = r.map (F.act b u) := by
  have h := (r.kernel (a-b)).mp (by rw [map_sub,he,sub_self])
  obtain ⟨v,hv⟩ := h
  rw [sub_eq_iff_eq_add.mp hv]
  change r.map (u.val _) = r.map (u.val b)
  rw [map_add,← nsmul_eq_mul,map_nsmul,nsmul_eq_mul,map_add, (r.kernel _).mpr
    (dvd_mul_right _ _),zero_add]

theorem Model.cartier (m : Model N l r x z s F)
    (d : ℕ → R) (hd : ∀ i ≤ l, ∀ j, F.field i (d j) = 0) (v : R) :
    CartierData p l F.op (weights p N s)
      (fun i => F.act (integralForm N x z d v (F.field i))) r.map (r.map (d (s (l+1)))) := by
  let : Fact p.Prime := ⟨m.prime⟩
  let G := fun i => integralForm N x z d v (F.field i)
  have ht (i : ℕ) (hi : i ≤ l) (j : ℕ) : r.reduce (F.field i) ((r.map ∘ d) j) = 0 := by
    rw [Function.comp_apply,r.reduce_map,hd i hi,map_zero]
  constructor
  · intro i hi X
    have hb := m.tower.contract_next m.prime m.odd m.large _ _
      (m.tower.basis i hi.le) (m.tower.basis (i+1) hi) (m.positive _ (by omega))
      (m.hol _ hi) (m.next i hi.le) _ (ht i hi.le) (r.map v)
    have hh : r.map ((F.field i)^[p-1] (G i)) =
        r.map (weights p N s i * (G (i+1) - d (s (i+1)))) := by
      rw [← r.iterate_map,map_mul,map_natCast,weights_cast K p N s,map_sub]
      simp only [G,reduce_form,hwt]
      exact hb
    have hj := F.reduce_act r hh (F.op (i+1) * X)
    rw [F.act_scale,map_mul r.map,map_natCast r.map] at hj
    have he : F.act (G (i+1)-d (s (i+1))) (F.op (i+1)*X) =
        F.act (G (i+1)) (F.op (i+1)*X) := by
      rw [mul_comm,F.act_mul,F.act_mul,F.act_op,F.act_op,map_sub,hd _ hi,sub_zero]
    rw [he] at hj
    rw [mul_comm (F.op i ^ (p-1)),F.act_mul,F.act_pow]
    exact hj
  · have hw := m.tower.contract_last m.prime m.odd m.large _ (m.tower.basis l le_rfl)
      m.pole m.bound (m.next _ le_rfl) _ (ht l le_rfl) (r.map v)
    rw [F.act_pow,← r.iterate_map,reduce_form,weights_cast K p N s,neg_mul]
    exact hw
end MixedDerivatives
