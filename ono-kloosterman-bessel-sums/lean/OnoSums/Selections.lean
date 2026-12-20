module

public import OnoSums.RowValues

@[expose] public section
noncomputable section
namespace OnoSums

variable {U H J : Type} [Fintype U] [Fintype H]

theorem linear_left {x : U → ℂ} (y : H → ℂ) {z : ℂ}
    (h : linearValue (normalized x) z) :
    linearValue (normalized (Sum.elim x y)) z := by
  obtain ⟨w,rfl⟩ := h
  refine ⟨fun o => o.elim (w none) (Sum.elim (fun i => w (some i)) (fun _ => 0)),?_⟩
  simp [row,Fintype.sum_option,Fintype.sum_sum_type,normalized]

theorem linear_right (x : U → ℂ) {y : H → ℂ} {z : ℂ}
    (h : linearValue (normalized y) z) :
    linearValue (normalized (Sum.elim x y)) z := by
  obtain ⟨w,rfl⟩ := h
  refine ⟨fun o => o.elim (w none) (Sum.elim (fun _ => 0) (fun i => w (some i))),?_⟩
  simp [row,Fintype.sum_option,Fintype.sum_sum_type,normalized]

variable {I : J → Type} [Fintype J] [∀ j, Fintype (I j)]
    [DecidableEq U] [DecidableEq H]
    {D : ∀ j, PlaneData (I j)} {L : J → WeightLevel}
    {C : Classes (Σ j, I j) U H} {a : Fourier}
    (hc : ∀ j, (D j).Comparison a (L j)) (hs : Shares D L C)
    (hx : expansion a) (hi : AlgebraicIndependent A (plusPi (parameters C L)))

include hc hs hx hi

theorem independence_list {T : Type} (j : T → J) (s : T → Sign) (m n : T → ℕ+)
    (hk : (∃ i, s i = .ordinary) → ∀ j j', (L j).k = (L j').k) :
    AlgebraicIndependent A (fun i => sums (L (j i)) (s i) (m i) (n i)) ↔
    LinearIndependent A (fun i => sums (L (j i)) (s i) (m i) (n i)) := by
  apply forms_iff (independent_normalized hi)
  intro i
  cases he : s i with
  | modified =>
    exact linear_right _ (modified_linear (hc _) hx (slope_matrix hs (j i)) (m i) (n i))
  | ordinary =>
    exact linear_left _ (ordinary_linear (hc _) hx
      (scale_matrix hs (hk ⟨i,he⟩) (j i)) (m i) (n i))

omit [Fintype H] in
theorem test_list (j : J) (m n : ℕ+) :
    series .modified (L j) m n = 0 ↔
      (D j).constantTerm (fun i => C.shift ⟨j,i⟩) m n = 0 ∧
      ∀ u, combine ((D j).weights m n) (slopeMatrix C j) u = 0 := by
  have hb : AlgebraicIndependent piField C.beta :=
    (over_pi hi).comp Sum.inr Sum.inr_injective
  exact PlaneData.finite_test (hc j) hx (slope_matrix hs j) hb m n

omit hx in
theorem prediction (hk : ∀ j j', (L j).k = (L j').k) (j : J) (m n : ℕ+)
    (hne : a (L j) .ordinary m n ≠ 0) : Transcendental piField (a (L j) .ordinary m n) := by
  have ht : AlgebraicIndependent piField (C.base (weightsOf I L)) :=
    (over_pi hi).comp Sum.inl Sum.inl_injective
  exact PlaneData.fonseca (hc j) (scale_matrix hs hk j) ht m n hne

theorem diagonal_prediction (hk : ∀ j j', (L j).k = (L j').k)
    (B : Systems WeightLevel) (hr : realization a B) (ho : orbit B) (j : J) (m : ℕ+) :
    series .ordinary (L j) m m ≠ 0 ∧
    Transcendental (joint a) (series .ordinary (L j) m m : ℂ) := by
  have ht : AlgebraicIndependent piField (C.base (weightsOf I L)) :=
    (over_pi hi).comp Sum.inl Sum.inl_injective
  exact PlaneData.diagonal_sum (hc j) hx (scale_matrix hs hk j) ht B hr ho m

end OnoSums
