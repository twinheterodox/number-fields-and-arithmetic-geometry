module

public import OnoSums.Residues

@[expose] public section
noncomputable section
namespace OnoSums
open Filter Topology ComplexConjugate

def kernel (l : ℕ) (z s : ℂ) : ℂ := conj z ^ l / (Complex.normSq z : ℂ) ^ s

theorem kernel_mul (l : ℕ) (x y s : ℂ) :
    kernel l (x*y) s = kernel l x s * kernel l y s := by
  rw [kernel,kernel,kernel,map_mul,mul_pow,map_mul,Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _),
    div_mul_div_comm]

theorem kernel_critical (l : ℕ) {z : ℂ} (hz : z ≠ 0) :
    kernel l z l = (z ^ l)⁻¹ := by
  rw [kernel,Complex.cpow_natCast,← Complex.mul_conj,mul_pow]
  have h : conj z ^ l ≠ 0 := pow_ne_zero _ (by simpa)
  field_simp

/-- The outer index ranges over the ideal classes and residue classes.
The inner index enumerates the nonzero points of each conjugate coset.
Only series in the common region of absolute convergence are used.
The torsion value input concerns the scaled lattice only. -/
structure LatticeData (l : ℕ) (Ω value : ℂ) where
  ideal : IdealExpansion
  K : ideal.Index → ℂ → ℂ
  L : ℂ → ℂ
  region : Set ℂ
  center : ℂ
  connected : IsPreconnected region
  inside : center ∈ region
  critical : (l : ℂ) ∈ region
  additive : ∀ᶠ s in 𝓝 center,
    HasSum (fun v => ideal.raw v s * kernel l (ideal.z v) s) (L s)
  lattice : ∀ᶠ s in 𝓝 center, ∀ i : ideal.Index,
    HasSum (fun j : {v // ideal.residue v = i} => kernel l (Ω*ideal.z j.val) s) (K i s)
  contL : AnalyticOnNhd ℂ (fun s => kernel l Ω s * L s) region
  contK : let _ := ideal.indices
          AnalyticOnNhd ℂ (fun s => ∑ i, ideal.weight i s * K i s) region
  special : L l = value
  algebraic : ∀ i, ideal.w i l ∈ A
  torsion : ∀ i, K i l ∈ A

theorem additive_value {l : ℕ} {Ω value : ℂ} (hΩ : Ω ≠ 0)
    (d : LatticeData l Ω value) : Scaled (Ω^l) value := by
  let _ := d.ideal.indices
  have he : (fun s => kernel l Ω s * d.L s) =ᶠ[𝓝 d.center]
      (fun s => ∑ i, d.ideal.weight i s * d.K i s) := by
    filter_upwards [d.additive,d.lattice] with s hL hK
    apply HasSum.unique _ (hasSum_fintype _)
    have hh := (Equiv.sigmaFiberEquiv d.ideal.residue).hasSum_iff.mpr
      (hL.mul_left (kernel l Ω s))
    refine hh.sigma ?_
    intro i
    convert (hK i).mul_left (d.ideal.weight i s) using 1
    funext j
    change kernel l Ω s * (d.ideal.raw j.val s * kernel l (d.ideal.z j.val) s) = _
    rw [d.ideal.periodic,j.property,kernel_mul]
    ring
  have hv := d.contL.eqOn_of_preconnected_of_eventuallyEq d.contK d.connected
    d.inside he d.critical
  dsimp only at hv
  rw [d.special,kernel_critical l hΩ] at hv
  have hm : (Ω^l)⁻¹ * value ∈ A := by
    rw [hv]
    exact A.sum_mem fun i _ => A.mul_mem (d.ideal.algebraic d.algebraic i) (d.torsion i)
  refine ⟨⟨_,hm⟩,?_⟩
  change value = (Ω^l)⁻¹ * value * Ω^l
  field_simp

end OnoSums
