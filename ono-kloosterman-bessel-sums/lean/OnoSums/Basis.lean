module

public import OnoSums.Monodromy

@[expose] public section
noncomputable section
namespace OnoSums.PlaneData

variable {I : Type} [Fintype I]

/-- The transported oldform basis. The good eigenvalues distinguish
primitive forms. The coordinate comparison is given before splitting
the two components of the involution. -/
structure BasisData (d : PlaneData I) (a : Fourier) (p : WeightLevel) where
  scale : ∀ i, d.t i ≠ 0
  good : ℕ → Prop
  eigen : ℕ → I → A
  adjoint : ∀ l, good l → ∀ i j, eigen l i * d.M i j = eigen l j * d.M i j
  copies : ∀ i j, (∀ l, good l → eigen l i = eigen l j) →
    d.t i = d.t j ∧ d.slope i = d.slope j
  primitive : ∀ i, ∃ j, (∀ l, good l → eigen l i = eigen l j) ∧ d.u 1 j = 1
  normalization : ∀ i, d.Q 1 i = ((p.k-2).factorial : A) * d.u 1 i
  perfect : Function.Injective d.pair
  expansion : Separates d.u
  positive : ∀ (m n : ℕ+), a p .ordinary m n = row (d.u n) (d.pos m)
  weak : ∀ (m n : ℕ+), a p .modified m n = (d.H m n : ℂ) + row (d.u n) (d.corr m)
  petersson : ∀ m i, (d.Q m i : ℂ) = -d.pair (fun j => d.pos m j / d.t j) i
  betti : ∀ m i, ((d.mu m i : ℂ) + d.corr m i,(d.nu m i : ℂ)) =
    (-d.pos m i) • imageU (d.t i) (d.slope i)

variable {d : PlaneData I} {a : Fourier} {p : WeightLevel}

theorem compare_basis (B : BasisData d a p) : d.Comparison a p := by
  refine ⟨B.scale,B.perfect,?_,?_,B.expansion,?_,B.petersson,?_,?_⟩
  · exact fun i j h => B.copies i j fun l hl => mul_right_cancel₀ h (B.adjoint l hl i j)
  · intro i
    obtain ⟨j,hj,he⟩ := B.primitive i
    obtain ⟨ht,hb⟩ := B.copies _ _ hj
    refine ⟨j,ht,hb,?_⟩
    rw [B.normalization,he,mul_one]
    exact_mod_cast (Nat.factorial_pos (p.k-2)).ne'
  · rintro (_|_) m n
    · exact B.weak m n
    · simpa [cusp,offset] using B.positive m n
  · intro m i
    have h := congrArg Prod.snd (B.betti m i)
    simpa [imageU,div_eq_mul_inv] using h
  · intro m i
    have h := congrArg Prod.fst (B.betti m i)
    simpa [imageU,div_eq_mul_inv,mul_left_comm,mul_comm,mul_assoc] using h

end OnoSums.PlaneData
