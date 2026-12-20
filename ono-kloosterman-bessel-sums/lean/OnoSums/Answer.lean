module

public import OnoSums.TestData

@[expose] public section
noncomputable section
namespace OnoSums

/-- Both first-row identities and recovery of π, separately for each sign. -/
theorem first_rows {J : Type} [Nonempty J] (L : J → WeightLevel) (a : Fourier)
    {I : J → Type} [∀ j, Fintype (I j)] (D : ∀ j, PlaneData (I j))
    (basis : ∀ j, (D j).BasisData a (L j)) (hx : expansion a)
    (zero : ∀ j, (D j).AtZero) (pole : ∀ j, (D j).AtPole 1) (s : Sign) :
    rowsField L a s true = rowsField L a s false ∧
    rowsField L sums s true = rowsField L sums s false ∧
    rowsField L sums s false = withPi (rowsField L a s false) := by
  apply first_index (fun j => PlaneData.compare_basis (basis j)) hx s
  intro j
  cases s
  · exact PlaneData.at_pole (pole j)
  · exact PlaneData.at_zero (zero j) _

section Lists
variable {U H J : Type} [Fintype U] [Fintype H] [DecidableEq U] [DecidableEq H]
  [Fintype J] {I : J → Type} [∀ j, Fintype (I j)]
  (L : J → WeightLevel) (a : Fourier) (D : ∀ j, PlaneData (I j))
  (basis : ∀ j, (D j).BasisData a (L j))
  (F : U ⊕ H → Frame) (P : Partition D L F) (T : Monodromy F)
  (B : Systems WeightLevel) (hr : realization a B) (ho : orbit B)

include basis P T hr ho

/-- The six degrees, pure transcendence and both intersections. -/
theorem field_degrees [Nonempty J] (hx : expansion a)
    (zero : ∀ j, (D j).AtZero) (pole : ∀ j, (D j).AtPole 1) (first : Bool) :
    FieldTable (rowsField L a .ordinary first) (rowsField L a .modified first)
      (rowsField L sums .ordinary first) (rowsField L sums .modified first)
      (Fintype.card U) (Fintype.card H) := by
  have hc := fun j => PlaneData.compare_basis (basis j)
  obtain ⟨C,_,_,_,hs,hi⟩ := independent_classes hc P T B hr ho
  refine list_table hc hs hx ?_ B hr ho (AlgebraicIndependent.option_iff.mp hi).1 first
  rintro j (_|_)
  · exact PlaneData.at_pole (pole j)
  · exact PlaneData.at_zero (zero j) _

/-- Algebraic and linear independence agree for modified sums, and for
both signs together at any one fixed weight. -/
theorem sums_independence (hx : expansion a) {R : Type} [Fintype R]
    (j : R → J) (s : R → Sign) (m n : R → ℕ+)
    (hk : (∃ i, s i = .ordinary) → ∀ j j', (L j).k = (L j').k) :
    AlgebraicIndependent A (fun i => sums (L (j i)) (s i) (m i) (n i)) ↔
    LinearIndependent A (fun i => sums (L (j i)) (s i) (m i) (n i)) := by
  have hc := fun j => PlaneData.compare_basis (basis j)
  obtain ⟨C,_,_,_,hs,hi⟩ := independent_classes hc P T B hr ho
  exact independence_list hc hs hx hi j s m n hk

/-- Fonseca's prediction over the algebraic numbers with π. A singleton
list applies at every individual weight and level. -/
theorem fonseca_prediction (hk : ∀ j j', (L j).k = (L j').k)
    (j : J) (m n : ℕ+) (hn : a (L j) .ordinary m n ≠ 0) :
    Transcendental piField (a (L j) .ordinary m n) := by
  have hc := fun j => PlaneData.compare_basis (basis j)
  obtain ⟨C,_,_,_,hs,hi⟩ := independent_classes hc P T B hr ho
  exact prediction hc hs hi hk j m n hn

/-- Every diagonal ordinary sum is nonzero and transcendental over the joint field. -/
theorem diagonal_ordinary (hx : expansion a) (hk : ∀ j j', (L j).k = (L j').k)
    (j : J) (m : ℕ+) :
    series .ordinary (L j) m m ≠ 0 ∧
    Transcendental (joint a) (series .ordinary (L j) m m : ℂ) := by
  have hc := fun j => PlaneData.compare_basis (basis j)
  obtain ⟨C,_,_,_,hs,hi⟩ := independent_classes hc P T B hr ho
  exact diagonal_prediction hc hs hx hi hk B hr ho j m

/-- The two algebraic projection columns exist. Every such choice works
for every pair of indices at this level and weight. -/
theorem vanishing_test (hx : expansion a) (j : J) :
    (∃ c d, TestColumns P j c d) ∧
    ∀ c d, TestColumns P j c d → ∀ m n : ℕ+,
      series .modified (L j) m n = 0 ↔
        vanishingRow (fun i => P.label ⟨j,i⟩) ((D j).H m n)
          ((D j).u n) ((D j).mu m) ((D j).nu m) c d = 0 := by
  refine ⟨columns_exist P j,?_⟩
  intro c d h m n
  have hc := fun j => PlaneData.compare_basis (basis j)
  obtain ⟨C,_,_,hf,_,hi⟩ := independent_classes hc P T B hr ho
  have hb : AlgebraicIndependent piField C.beta :=
    (over_pi hi).comp Sum.inr Sum.inr_injective
  rw [← show (fun u => (F (.inl u)).b) = C.beta from funext hf.slopes] at hb
  rw [PlaneData.finite_test (hc j) hx (read_test h (hc j).scale) hb]
  constructor
  · rintro ⟨h₀,h₁⟩
    funext k
    cases k with
    | none => exact h₀
    | some k => exact h₁ k
  · intro he
    exact ⟨congrFun he none,fun k => congrFun he (some k)⟩

end Lists
end OnoSums
