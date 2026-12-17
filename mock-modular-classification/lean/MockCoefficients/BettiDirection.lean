module

public import MockCoefficients.DegreeSlopes

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Period
open IntermediateField Cardinal
variable {K E : IntermediateField ℚ ℂ} {ι : Type}

theorem direction_ne {w p d : Plane} {b c : ℂ}
    (hn : wedge w p ≠ 0) (he : p + b • w = c • d) : wedge w d ≠ 0 := by
  intro h
  apply hn
  rw [eq_sub_of_add_eq he]
  simp only [wedge,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  unfold wedge at h
  linear_combination c * h

theorem direction_slopes [Finite ι] {w : ι → ℕ} {x : Entries ι}
    (C : ι → K × K × K × K) {b : ι → ℂ}
    (hn : x none ≠ 0) (hd : ∀ i, det i x ≠ 0)
    (hc : ∀ i, x none ^ w i * det i x ∈ K)
    (hr : 1 + 3 * (Nat.card ι : Cardinal) ≤ Algebra.trdeg K (adjoin K (Set.range x)))
    (ht : ∀ i, ∃ c : ℂ, other i x + b i • hol i x = c • betti (C i) (hol i x)) :
    AlgebraicIndependent K (fun j => fixed j x) ∧ AlgebraicIndependent (base K x) b := by
  have H (i) : wedge (hol i x) (betti (C i) (hol i x)) ≠ 0 := by
    obtain ⟨c,he⟩ := ht i
    exact direction_ne (by rw [hol_wedge i (hd i)]; exact inv_ne_zero (hd i)) he
  have hb : gradients C x = b := by
    funext i
    obtain ⟨c,he⟩ := ht i
    exact slope_eq (H i) he
  rw [← hb]
  exact independent_of_degree C hn hd hc H hr

end Period
end MockCoefficients
