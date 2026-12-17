module

public import MockCoefficients.OldPullback

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Jet
open Complex Projection Filter Function
open scoped ComplexConjugate Topology ContDiff Classical

open UpperHalfPlane hiding I
open Arcs Coordinates Finset
open scoped Modular ModularForm

variable {M r q w d : ℕ} {F G : ℂ → ℂ} {z : ℂ}

open CongruenceSubgroup

theorem conjugate_parameter (t : ℝ) (z : ℂ) :
    conj (Periodic.qParam t (-conj z)) = Periodic.qParam t z := by
  rw [Periodic.qParam,Periodic.qParam,← exp_conj]
  simp [map_ofNat]

theorem QSeries.sharp_series {t : ℝ} {a : ℕ → ℂ} (h : QSeries t F a) :
    QSeries t (sharp F) (fun n => conj (a n)) := by
  refine ⟨h.pos,fun z hz => ?_⟩
  have hu : -conj z ∈ upper := by
    change 0 < (-conj z).im
    simpa using (show 0 < z.im from hz)
  simpa only [sharp,map_mul,map_pow,conjugate_parameter] using
    Complex.hasSum_conj'.mpr (h.sum _ hu)

theorem old_anti (hd : 0 < d) {L N : ℕ} (hn : L*d ∣ N) (r : ℕ) (g : ℂ → ℂ) :
    oldClass hd hn r (antiClass (Gamma1 L) r g) =
      antiClass (Gamma1 N) r (Arithmetic.dilate d g) := by
  have he := old_reflection hd hn r (holClass (Gamma1 L) r (sharp g))
  rw [old_hol,reflection_hol,reflection_hol,sharp_twice,map_smul,
    show sharp (Arithmetic.dilate d (sharp g)) = Arithmetic.dilate d g by
      funext u; simp [sharp,Arithmetic.dilate]] at he
  exact smul_right_injective _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) he

/-- An affine change of the two vectors representing the Hodge lines
is transported by the same degeneracy map on both basis vectors. -/
theorem old_slope (hd : 0 < d) {L N : ℕ} (hn : L*d ∣ N) {f : ℂ → ℂ}
    {v : DifferentialClass (Gamma1 L) r} {c b : ℂ}
    (h : (reflection L).pullClass r (holClass (Gamma1 L) r f) =
      c • (v + b • holClass (Gamma1 L) r f)) :
    (reflection N).pullClass r (holClass (Gamma1 N) r (Arithmetic.dilate d f)) =
      c • (oldClass hd hn r v + b • holClass (Gamma1 N) r (Arithmetic.dilate d f)) := by
  rw [← old_hol hd hn,← old_reflection,h,map_smul,map_add,map_smul]

end Jet
end MockCoefficients
