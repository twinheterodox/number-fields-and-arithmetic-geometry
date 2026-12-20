module

public import OnoSums.Counts

@[expose] public section
noncomputable section
namespace OnoSums

open IntermediateField

theorem rows_joint {J : Type} {L : J → WeightLevel} {a : Fourier} {s : Sign} :
    rowsField L a s false ≤ joint a := by
  apply rows_le.mpr
  intro j m n _
  apply le_iSup (field a) (L j)
  exact subset_adjoin A _ ⟨s,m,n,m.prop,n.prop,rfl⟩

variable {J U H : Type} {I : J → Type} [Fintype J] [∀ j, Fintype (I j)]
    [DecidableEq U] [DecidableEq H]
    {D : ∀ j, PlaneData (I j)} {L : J → WeightLevel}
    {C : Classes (Σ j, I j) U H} {a : Fourier}
    (hc : ∀ j, (D j).Comparison a (L j)) (hs : Shares D L C)

def parameters (C : Classes (Σ j, I j) U H) (L : J → WeightLevel) :=
  Sum.elim (C.base (weightsOf I L)) C.beta

include hc hs in
theorem joint_independence (B : Systems WeightLevel) (hr : realization a B) (ho : orbit B)
    (hi : AlgebraicIndependent A (parameters C L)) :
    AlgebraicIndependent A (plusPi (parameters C L)) := by
  have hle : gen (parameters C L) ≤ joint a := by
    rw [parameters,gen_sum,← hs.positive,← hs.negative,← coefficient_fields hc .ordinary false,
      ← coefficient_fields hc .modified false]
    exact sup_le rows_joint rows_joint
  let : Algebra (gen (parameters C L)) (joint a) := (inclusion hle).toAlgebra
  have : IsScalarTower (gen (parameters C L)) (joint a) ℂ :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact pi_independent hi (fun h => separation_pi a B hr ho (IsAlgebraic.tower_top (joint a) h))

include hc hs in
theorem list_table [Nonempty J] [Fintype U] [Fintype H]
    (hx : expansion a) (hb : ∀ j s, Boundary (D j).u ((D j).extra s 1))
    (B : Systems WeightLevel) (hr : realization a B) (ho : orbit B)
    (hi : AlgebraicIndependent A (parameters C L)) (first : Bool) :
    FieldTable (rowsField L a .ordinary first) (rowsField L a .modified first)
      (rowsField L sums .ordinary first) (rowsField L sums .modified first)
      (Fintype.card U) (Fintype.card H) := by
  have he (s : Sign) := sum_fields hc hx s (fun j => outside_of_boundary (hb j s)) first
  rw [he,he,coefficient_fields hc,coefficient_fields hc,coefficient_fields hc,
    coefficient_fields hc,hs.positive,hs.negative]
  exact counts (joint_independence hc hs B hr ho hi)

variable [Fintype U] [Fintype H]

def slopeMatrix (C : Classes (Σ j, I j) U H) (j : J) (i : I j) : U → A :=
  Sum.elim (fun u => Pi.single u (C.gain ⟨j,i⟩)) (fun _ => 0) (C.label ⟨j,i⟩)

def scaleMatrix (C : Classes (Σ j, I j) U H) (j : J) (i : I j) : U ⊕ H → A :=
  Pi.single (C.label ⟨j,i⟩) (C.mult ⟨j,i⟩)

theorem single_row {T : Type} [Fintype T] [DecidableEq T] (u : T) (c : A) (x : T → ℂ) :
    row (Pi.single u c) x = (c : ℂ) * x u := by
  rw [row,Finset.sum_eq_single u]
  · simp
  · intro b _ h; simp [h]
  · simp

include hs in
omit [Fintype J] [∀ j, Fintype (I j)] [DecidableEq H] [Fintype H] in
theorem slope_matrix (j : J) (i : I j) :
    (D j).slope i = (C.shift ⟨j,i⟩ : ℂ) + row (slopeMatrix C j i) C.beta := by
  rw [hs.slopes,Classes.slope,slopeMatrix]
  cases C.label ⟨j,i⟩ with
  | inl u => rw [Sum.elim_inl,Sum.elim_inl,single_row]
  | inr _ => simp [row]

include hs in
theorem scale_matrix (hk : ∀ j j', (L j).k = (L j').k) (j : J) (i : I j) :
    (D j).t i = row (scaleMatrix C j i) (C.base (weightsOf I L)) := by
  rw [hs.scales,scaleMatrix,single_row,C.power_fixed (weightsOf I L) (fun i i' _ => hk i.1 i'.1)]
  rfl

end OnoSums
