module

public import OnoSums.Powers

@[expose] public section
noncomputable section
namespace OnoSums

open IntermediateField

/-- The left labels count non-CM twist classes, the right labels count CM fields.
The copies include all oldforms at all list entries. -/
structure Classes (I U H : Type) where
  label : I → U ⊕ H
  covers : Function.Surjective label
  x : U ⊕ H → ℂ
  nz : ∀ j, x j ≠ 0
  beta : U → ℂ
  mult : I → A
  unit : ∀ i, mult i ≠ 0
  shift : I → A
  gain : I → A
  invertible : ∀ i u, label i = Sum.inl u → gain i ≠ 0

namespace Classes
variable {I U H : Type} (C : Classes I U H)

def degree (k : I → ℕ) (i : I) :=
  Sum.elim (fun _ => 1) (fun _ => k i - 1) (C.label i)

def scale (k : I → ℕ) (i : I) :=
  (C.mult i : ℂ) * C.x (C.label i) ^ C.degree k i

def slope (i : I) :=
  (C.shift i : ℂ) + (C.gain i : ℂ) * Sum.elim C.beta (fun _ => 0) (C.label i)

theorem slope_iff (E : IntermediateField A ℂ) :
    (∀ i, C.slope i ∈ E) ↔ gen C.beta ≤ E := by
  rw [gen_le]
  constructor
  · intro h u
    obtain ⟨i,hi⟩ := C.covers (.inl u)
    have he := E.sub_mem (h i) (alg_mem E (C.shift i))
    rw [slope,hi,add_sub_cancel_left] at he
    exact (scale_mem E (C.invertible i u hi) _).mp he
  intro h i
  refine E.add_mem (alg_mem E _) (E.mul_mem (alg_mem E _) ?_)
  cases C.label i with
  | inl u => exact h u
  | inr _ => exact E.zero_mem

variable [Fintype I] [DecidableEq U] [DecidableEq H]

def base (k : I → ℕ) := generators C.label (C.degree k) C.x

theorem scale_iff (k : I → ℕ) (E : IntermediateField A ℂ) :
    (∀ i, C.scale k i ∈ E) ↔ gen (C.base k) ≤ E := by
  rw [base,powers_le C.nz]
  exact forall_congr' fun i => scale_mem E (C.unit i) _

theorem power_fixed (k : I → ℕ)
    (hk : ∀ i j, C.label i = C.label j → k i = k j) (i : I) :
    C.base k (C.label i) = C.x (C.label i) ^ C.degree k i := by
  unfold base generators commonPower
  congr 1
  apply Nat.dvd_antisymm
  · apply Finset.gcd_dvd
    simp
  apply Finset.dvd_gcd
  intro j hj
  have h := (Finset.mem_filter.mp hj).2
  rw [degree,degree,h,hk j i h]

end Classes

variable {J U H : Type} {I : J → Type}
    {D : ∀ j, PlaneData (I j)} {L : J → WeightLevel}
    {C : Classes (Σ j, I j) U H}

def weightsOf (I : J → Type) (L : J → WeightLevel) (i : Σ j, I j) := (L i.1).k

structure Shares (D : ∀ j, PlaneData (I j)) (L : J → WeightLevel)
    (C : Classes (Σ j, I j) U H) : Prop where
  scales : ∀ j i, (D j).t i = C.scale (weightsOf I L) ⟨j,i⟩
  slopes : ∀ j i, (D j).slope i = C.slope ⟨j,i⟩

theorem planes_le {s : Sign} {E : IntermediateField A ℂ} :
    planeField D s ≤ E ↔ ∀ j i, (D j).param s i ∈ E := by
  rw [planeField,IntermediateField.adjoin_le_iff]
  constructor
  · exact fun h j i => h ⟨j,i,rfl⟩
  · rintro h _ ⟨j,i,rfl⟩
    exact h j i

theorem Shares.negative (hs : Shares D L C) :
    planeField D .modified = gen C.beta := by
  apply eq_of_forall_ge_iff
  intro E
  rw [planes_le,← C.slope_iff,Sigma.forall]
  simp only [PlaneData.param,hs.slopes]

variable [Fintype J] [∀ j, Fintype (I j)] [DecidableEq U] [DecidableEq H]

theorem Shares.positive (hs : Shares D L C) :
    planeField D .ordinary = gen (C.base (weightsOf I L)) := by
  apply eq_of_forall_ge_iff
  intro E
  rw [planes_le,← C.scale_iff,Sigma.forall]
  simp only [PlaneData.param,hs.scales]

end OnoSums
