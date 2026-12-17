module

public import MockCoefficients.DegreePairs
public import MockCoefficients.InverseColumns

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Period
open IntermediateField Cardinal
variable {K E : IntermediateField ℚ ℂ} {ι : Type}

variable {x : Entries ι} (C : ι → K × K × K × K)

def gradients (x : Entries ι) (i : ι) : ℂ :=
  slope (hol i x) (other i x) (betti (C i) (hol i x))

theorem recover_from_slopes {w : ι → ℕ}
    (hn : x none ≠ 0) (hd : ∀ i, det i x ≠ 0)
    (hc : ∀ i, x none ^ w i * det i x ∈ K)
    (ht : ∀ i, wedge (hol i x) (betti (C i) (hol i x)) ≠ 0) :
    generated K x ≤ generated (base K x) (gradients C x) := by
  let E := generated (base K x) (gradients C x)
  have hb : base K x ≤ E := le_sup_left
  have hk : K ≤ E := le_sup_left.trans hb
  have hz : x none ∈ E := hb (member_generated K (fun j => fixed j x) none)
  apply generated_mono hk
  rintro (_|⟨i,j,k⟩)
  · exact hz
  have hD : det i x ∈ E := (Delta.unit_iff (E.pow_mem hz (w i)) (pow_ne_zero _ hn)).mp (hk (hc i))
  have hw : Delta.over E (hol i x) :=
    ⟨hb (hol_mem (K := K) i).1,hb (hol_mem (K := K) i).2⟩
  have hp : Delta.over E (other i x) := by
    have hW : wedge (hol i x) (other i x) ∈ E := by
      rw [hol_wedge i (hd i)]
      exact E.inv_mem hD
    exact (Delta.recover_iff hw (hw.motion hk (C i)) hW (ht i)).mpr
      (member_generated (base K x) (gradients C x) i)
  exact recover_entries i (hd i) hD hw hp j k

theorem independent_of_degree [Finite ι] {w : ι → ℕ}
    (hn : x none ≠ 0) (hd : ∀ i, det i x ≠ 0)
    (hc : ∀ i, x none ^ w i * det i x ∈ K)
    (ht : ∀ i, wedge (hol i x) (betti (C i) (hol i x)) ≠ 0)
    (hr : 1 + 3 * (Nat.card ι : Cardinal) ≤ Algebra.trdeg K (adjoin K (Set.range x))) :
    AlgebraicIndependent K (fun j => fixed j x) ∧
      AlgebraicIndependent (base K x) (gradients C x) := by
  refine independent_pair (le_trans ?_ hr) (recover_from_slopes C hn hd hc ht)
  let := Fintype.ofFinite ι
  rw [mk_option,mk_prod,lift_id,lift_id,mk_bool,Cardinal.mk_fintype,Nat.card_eq_fintype_card]
  exact le_of_eq (by ring)

end Period
end MockCoefficients
