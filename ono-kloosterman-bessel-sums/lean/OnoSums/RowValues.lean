module

public import OnoSums.LinearForms

@[expose] public section
noncomputable section
namespace OnoSums

variable {I : Type} [Fintype I]

def linearValue (x : I → ℂ) (z : ℂ) := ∃ w : I → A, z = row w x

theorem normalized_value {x : I → ℂ} {z : ℂ} {b c : A} (hb : b ≠ 0) {w : I → A}
    (he : tau * (b : ℂ) * z = (c : ℂ) + row w x) :
    linearValue (normalized x) z := by
  refine ⟨fun o => (b⁻¹ : A) * o.elim c w,?_⟩
  have hn : (b : ℂ) ≠ 0 := fun e => hb (Subtype.ext e)
  have hi : ((b⁻¹ : A) : ℂ) = (b : ℂ)⁻¹ := rfl
  rw [row,Fintype.sum_option]
  simp only [normalized,Option.elim_none,Option.elim_some,IntermediateField.coe_mul,hi]
  have hsum : ∑ i, (b : ℂ)⁻¹ * (w i : ℂ) * (x i / tau) =
      (b : ℂ)⁻¹ / tau * row w x := by
    rw [row,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum]
  have ht := tau_ne
  field_simp
  linear_combination he

variable {a : Fourier} {d : PlaneData I} {p : WeightLevel}
    (h : d.Comparison a p) (hf : expansion a)
    {J : Type} [Fintype J] {x : J → ℂ} {V : I → J → A} {b : I → A}

include h hf in
theorem modified_linear (hs : ∀ i, d.slope i = (b i : ℂ) + row (V i) x) (m n : ℕ+) :
    linearValue (normalized x) (series .modified p m n : ℂ) := by
  have he := d.modified_row h hs m n
  rw [hf p .modified m n m.prop n.prop,diagonal,zero_add] at he
  let B : A := ⟨_,factor_mem p m n⟩
  exact normalized_value (b := B) (fun e => factor_ne p (m := m) (n := n) m.prop n.prop
    (congrArg Subtype.val e)) he

include h hf in
theorem ordinary_linear (ht : ∀ i, d.t i = row (V i) x) (m n : ℕ+) :
    linearValue (normalized x) (series .ordinary p m n : ℂ) := by
  have he := d.ordinary_row h ht m n
  rw [hf p .ordinary m n m.prop n.prop] at he
  let B : A := ⟨_,factor_mem p m n⟩
  let c : A := if (m : ℕ) = n then -1 else 0
  have hc : (c : ℂ) = -diagonal .ordinary m n := by
    unfold c diagonal
    split <;> simp
  apply normalized_value (c := c) (w := combine (fun i => -d.weights m n i) V)
    (b := B) (fun e => factor_ne p (m := m) (n := n) m.prop n.prop (congrArg Subtype.val e))
  rw [hc,← he,neg_add_cancel_left]

end OnoSums
