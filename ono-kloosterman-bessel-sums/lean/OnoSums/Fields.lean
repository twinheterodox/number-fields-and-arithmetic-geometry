module

public import OnoSums.Recover

@[expose] public section
noncomputable section
namespace OnoSums

open IntermediateField
variable {J : Type}

/-- For a list of levels and weights the flag selects the first row only. -/
def rowsField (L : J → WeightLevel) (f : Fourier) (s : Sign) (first : Bool) :=
  IntermediateField.adjoin A {z | ∃ (j : J) (m n : ℕ+), (first = true → m = 1) ∧
    f (L j) s m n = z}

def sums : Fourier := fun p s m n => series s p m n

def withPi (E : IntermediateField A ℂ) :=
  E ⊔ IntermediateField.adjoin A {tau}

def planeField {I : J → Type} (D : ∀ j, PlaneData (I j)) (s : Sign) :=
  IntermediateField.adjoin A {z | ∃ j i, (D j).param s i = z}

theorem rows_le {f : Fourier} {s : Sign} {L : J → WeightLevel} {b : Bool}
    {E : IntermediateField A ℂ} : rowsField L f s b ≤ E ↔
      ∀ (j : J) (m n : ℕ+), (b = true → m = 1) → f (L j) s m n ∈ E := by
  rw [rowsField,IntermediateField.adjoin_le_iff]
  constructor
  · exact fun h j m n hb => h ⟨j,m,n,hb,rfl⟩
  · rintro h _ ⟨j,m,n,hb,rfl⟩
    exact h j m n hb

theorem withPi_le {E F : IntermediateField A ℂ} :
    withPi E ≤ F ↔ E ≤ F ∧ tau ∈ F := by
  rw [withPi,sup_le_iff,IntermediateField.adjoin_le_iff,Set.singleton_subset_iff]
  rfl

variable {a : Fourier} {L : J → WeightLevel} {I : J → Type}
  [∀ j, Fintype (I j)] {D : ∀ j, PlaneData (I j)}
  (h : ∀ j, (D j).Comparison a (L j))

include h

theorem coefficient_fields (s : Sign) (b : Bool) :
    rowsField L a s b = planeField D s := by
  apply le_antisymm
  · apply rows_le.mpr
    intro j m n _
    apply PlaneData.all_rows (h j) s (planeField D s) _ m n
    intro i
    apply IntermediateField.subset_adjoin
    exact ⟨j,i,rfl⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨j,i,rfl⟩
    exact PlaneData.read_first (h j) s _
      (fun n => rows_le.mp le_rfl j 1 n (fun _ => rfl)) i

theorem sum_fields [Nonempty J] (hx : expansion a) (s : Sign)
    (hout : ∀ j, Outside (D j).u ((D j).extra s 1)) (b : Bool) :
    rowsField L sums s b = withPi (rowsField L a s false) := by
  apply le_antisymm
  · apply rows_le.mpr
    intro j m n _
    obtain ⟨hc,ht⟩ := withPi_le.mp (le_refl (withPi (rowsField L a s false)))
    exact (bessel_iff hx s m n _ ht).mpr
      (hc (rows_le.mp le_rfl j m n (by simp)))
  · obtain ⟨j⟩ := ‹Nonempty J›
    have ht : tau ∈ rowsField L sums s b :=
      PlaneData.recover (h j) hx s 1 _ (hout j)
        (fun n => rows_le.mp le_rfl j 1 n (fun _ => rfl))
    refine withPi_le.mpr ⟨?_,ht⟩
    rw [coefficient_fields h s false,← coefficient_fields h s b]
    apply rows_le.mpr
    intro k m n hb
    exact (bessel_iff hx s m n _ ht).mp (rows_le.mp le_rfl k m n hb)

end OnoSums
