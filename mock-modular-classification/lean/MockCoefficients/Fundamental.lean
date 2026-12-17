module

public import MockCoefficients.CuspData

@[expose] public section
noncomputable section
namespace MockCoefficients
open Function


namespace Arcs
open Complex Filter MeasureTheory Set
open UpperHalfPlane hiding I
open scoped Matrix Modular MatrixGroups ModularForm Topology Classical

variable {H : ℂ → ℂ} {k : ℕ}

def point (x y : ℝ) (hy : 0 < y) : ℍ :=
  ⟨(x:ℂ) + y * I, by simpa using hy⟩

@[simp] theorem point_im (x y : ℝ) (hy : 0 < y) : (point x y hy).im = y := by
  change ((x:ℂ) + y * I).im = y
  simp

theorem horizontal (h : Continuous (restrictH H)) : Horizontal H := by
  intro y hy
  have hc : Continuous (fun x => point x y hy) := by
    apply isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun x : ℝ => (x:ℂ) + y * I)
    fun_prop
  exact h.comp hc

theorem bounded_trim (h : Continuous (restrictH H)) {g : Change} {u : ℝ} {c : ℂ}
    (ht : Tendsto (trim k H g u) atImInfty (𝓝 c)) :
    ∃ M : ℝ, ∀ z ∈ ModularGroup.fd, ‖trim k H g u z‖ ≤ M := by
  have hc : Continuous (trim k H g u) :=
    (atCusp_cont h g).mul (Continuous.cexp (continuous_const.mul continuous_coe))
  have hb : Asymptotics.IsBigO atImInfty (trim k H g u) (fun z => z.im ^ (0:ℝ)) := by
    simpa only [Real.rpow_zero] using ht.isBigO_one ℝ
  simpa only [Real.rpow_zero, mul_one] using
    ModularGroup.exists_bound_fundamental_domain_of_isBigO hc hb

namespace CuspData
variable (D : CuspData k H)

theorem uniform : ∃ M : ℝ, 0 ≤ M ∧
    ∀ g z, z ∈ ModularGroup.fd → ‖trim k H g (D.μ g) z‖ ≤ M := by
  let F (g : Change) := trim k H g (D.μ g)
  have hf : (range F).Finite := by
    refine (D.orbit.image2 (fun f (u : ℝ) => fun z : ℍ => f z * Complex.exp (I * u * (z:ℂ)))
      D.finite).subset ?_
    rintro _ ⟨g,rfl⟩
    exact ⟨_,mem_range_self g,_,mem_range_self g,rfl⟩
  let _ := hf.fintype
  have hu (f : range F) : ∃ M : ℝ, ∀ z ∈ ModularGroup.fd, ‖f.val z‖ ≤ M := by
    obtain ⟨g,e⟩ := f.property
    rw [← e]
    exact bounded_trim D.continuous (D.tends g)
  choose R hR using hu
  obtain ⟨M,hM⟩ := (finite_range R).bddAbove
  refine ⟨max M 0,le_max_right _ _,fun g z hz => ?_⟩
  exact (hR ⟨_,mem_range_self g⟩ z hz).trans ((hM (mem_range_self _)).trans (le_max_left _ _))

end CuspData
end Arcs

end MockCoefficients
