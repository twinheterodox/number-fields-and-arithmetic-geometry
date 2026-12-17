module

public import MockCoefficients.LinearCusp
public import MockCoefficients.PolarFunctional

@[expose] public section
noncomputable section
namespace MockCoefficients
open Function


namespace Arcs
open Complex Filter MeasureTheory Set
open UpperHalfPlane hiding I
open scoped Matrix Modular MatrixGroups ModularForm Topology Classical

open scoped Manifold

variable {ι : Type} [Fintype ι] {Γ : Subgroup Change} {k : ℕ}

/-- A finite list of weakly holomorphic forms with common pole bounds.
The expansion at infinity uses period one. -/
structure Family (ι : Type) (Γ : Subgroup Change) (k : ℕ) where
  F : ι → ℂ → ℂ
  inv : ∀ i, Invariant Γ k (F i)
  cont : ∀ i, Continuous (restrictH (F i))
  d : ℕ
  atInf : ∀ i, Expansion 1 d (restrictH (F i))
  width : Change → ℝ
  pos : ∀ g, 0 < width g
  depth : Change → ℕ
  atAll : ∀ g i, Expansion (width g) (depth g) (atCusp k (F i) g)

namespace Family
variable (V : Family ι Γ k)

def total (c : ι → ℂ) := ∑ i, c i • V.F i
def positive (n : ℕ) (i : ι) := laurent (V.F i) V.d (n+1)
def localRow (g : Change) (l : ℕ) (i : ι) :=
  entry (V.width g) (V.depth g) (atCusp k (V.F i) g) l

theorem restrict_total (c : ι → ℂ) :
    restrictH (V.total c) = ∑ i, c i • restrictH (V.F i) := by
  funext z
  simp [total,restrictH,Finset.sum_apply]

theorem atCusp_total (c : ι → ℂ) (g : Change) :
    atCusp k (V.total c) g = ∑ i, c i • atCusp k (V.F i) g := by
  simp only [atCusp,V.restrict_total,SlashAction.sum_slash,ModularForm.SL_smul_slash]

theorem invariant (c : ι → ℂ) : Invariant Γ k (V.total c) := by
  intro g hg
  simp only [V.restrict_total,SlashAction.sum_slash,ModularForm.SL_smul_slash,
    fun i => V.inv i g hg]

theorem continuous (c : ι → ℂ) : Continuous (restrictH (V.total c)) := by
  rw [V.restrict_total]
  simpa only [Finset.sum_fn] using continuous_finsetSum Finset.univ
    (fun i _ => (V.cont i).const_smul (c i))

theorem localEntry (c : ι → ℂ) (g : Change) (l : ℕ) :
    Expansion (V.width g) (V.depth g) (atCusp k (V.total c) g) ∧
    entry (V.width g) (V.depth g) (atCusp k (V.total c) g) l =
      Density.row (V.localRow g l) c := by
  rw [V.atCusp_total]
  exact entry_sum Finset.univ _ c (V.pos g) (V.atAll g) l

theorem atInfinity (c : ι → ℂ) (n : ℕ) :
    Expansion 1 V.d (restrictH (V.total c)) ∧
    laurent (V.total c) V.d (n+1) = Density.row (V.positive n) c := by
  change _ ∧ entry 1 V.d (restrictH (V.total c)) (n+1+V.d) = _
  rw [V.restrict_total]
  exact entry_sum Finset.univ _ c zero_lt_one V.atInf (n+1+V.d)

end Family
end Arcs


namespace Arcs
open Complex Filter MeasureTheory Set
open UpperHalfPlane hiding I
open scoped Matrix Modular MatrixGroups ModularForm Topology Classical

open scoped Manifold

namespace Family
variable {ι : Type} [Fintype ι] {Γ : Subgroup Change} [Γ.FiniteIndex] {k : ℕ}
  (V : Family ι Γ k) {g : Change} {l : ℕ}

theorem progression (hl : l < V.depth g) (c : ι → ℂ)
    (hp : Density.row (V.localRow g l) c ≠ 0) :
    ∃ q r : ℕ, 0 < q ∧ ∀ᶠ n : ℕ in atTop, n ≡ r [MOD q] →
      Density.row (V.positive (n-1)) c ≠ 0 := by
  have e := V.localEntry c g l
  have hu := e.1.pole hl (e.2 ▸ hp : entry _ _ _ _ ≠ 0)
  have h := (V.atInfinity c 0).1
  obtain ⟨q,r,hq,hr⟩ := pole_lemma (d := V.d) (V.invariant c) (V.continuous c)
    (fun j => (V.localEntry c j 0).1.meromorphic) ⟨g,hu⟩ h.per h.hol h.bdd
  refine ⟨q,r,hq,?_⟩
  filter_upwards [hr,eventually_ge_atTop 1] with n hn h₁ hc
  rw [← (V.atInfinity c _).2, Nat.sub_add_cancel h₁]
  exact hn hc

/-- The polar case requires no prime-value estimates or period independence.
The algebraic rows are the Fourier coefficients of the weakly holomorphic basis. -/
theorem abundant {a w : ℕ → ℂ} {c : ι → ℂ}
    (hl : l < V.depth g)
    (hP : ∀ i, V.localRow g l i ∈ algebraicClosure ℚ ℂ)
    (hB : ∀ n i, V.positive n i ∈ algebraicClosure ℚ ℂ)
    (hp : Transcendental ℚ (Density.row (V.localRow g l) c))
    (hw : ∀ n, w n ∈ algebraicClosure ℚ ℂ)
    (he : ∀ n, Density.row (V.positive n) c = w n * a n) :
    Density.Abundant (Density.transcends a) :=
  Density.polar_abundance hP hB hp hw he (V.progression hl)

end Family
end Arcs

end MockCoefficients
