module

public import OnoSums.Fields

@[expose] public section
noncomputable section
namespace OnoSums
open Filter Topology

variable {I : Type} [Fintype I]

/-- Limits of the Fourier expansions at a cusp, allowing normalization
by a common scalar at each height (for the principal part at 1/N). -/
def Boundary (u : ℕ+ → I → A) (b : ℕ+ → A) :=
  ∃ (w : ℕ → ℕ+ → ℂ) (U : ℕ → I → ℂ) (B : ℕ → ℂ) (z : ℂ),
    z ≠ 0 ∧
    (∀ l i, HasSum (fun n => (u n i : ℂ) * w l n) (U l i)) ∧
    (∀ l, HasSum (fun n => (b n : ℂ) * w l n) (B l)) ∧
    (∀ i, Tendsto (fun l => U l i) atTop (𝓝 0)) ∧
    Tendsto B atTop (𝓝 z)

theorem outside_of_boundary {u : ℕ+ → I → A} {b : ℕ+ → A} (hb : Boundary u b) :
    Outside u b := by
  classical
  obtain ⟨w,U,B,z,hz,hu,hb,ht,hl⟩ := hb
  intro f hf
  let c (i : I) := (f (Pi.single i 1) : ℂ)
  have hd (n : ℕ+) : (b n : ℂ) = ∑ i, c i * (u n i : ℂ) := by
    have he : u n = ∑ i, u n i • Pi.single i (1:A) := by
      ext i
      simp [Pi.single_apply]
    rw [← hf n]
    conv_lhs => rw [he,map_sum]
    simp [c,mul_comm]
  have he (l : ℕ) : B l = ∑ i, c i * U l i := by
    apply (hb l).unique
    simp_rw [hd,Finset.sum_mul,mul_assoc]
    exact hasSum_sum fun i _ => (hu l i).mul_left (c i)
  apply hz
  apply tendsto_nhds_unique hl
  rw [funext he]
  simpa using tendsto_finsetSum Finset.univ (fun i _ => (ht i).const_mul (c i))

theorem first_index {J : Type} [Nonempty J] {L : J → WeightLevel}
    {I : J → Type} [∀ j, Fintype (I j)] {D : ∀ j, PlaneData (I j)}
    {a : Fourier} (h : ∀ j, (D j).Comparison a (L j)) (hx : expansion a)
    (s : Sign) (hb : ∀ j, Boundary (D j).u ((D j).extra s 1)) :
    rowsField L a s true = rowsField L a s false ∧
    rowsField L sums s true = rowsField L sums s false ∧
    rowsField L sums s false = withPi (rowsField L a s false) := by
  have hs := sum_fields h hx s fun j => outside_of_boundary (hb j)
  exact ⟨(coefficient_fields h s true).trans (coefficient_fields h s false).symm,
    (hs true).trans (hs false).symm,hs false⟩

end OnoSums
