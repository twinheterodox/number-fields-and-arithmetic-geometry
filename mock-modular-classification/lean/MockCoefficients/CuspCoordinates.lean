module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.FD
public import MockCoefficients.PlaneArithmetic
public import MockCoefficients.Rank

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Arithmetic

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open UpperHalfPlane ModularForm CongruenceSubgroup MatrixGroups LaurentSeries
open scoped Classical ModularForm Modular Manifold
open Arcs
variable {N : ℕ} [NeZero N] {k : ℤ} {f g : ℍ → ℂ}


open Jet Coordinates Module
variable {r d : ℕ} {F G : ℂ → ℂ} {ι : Type}

/-- Choose pivot rows among the positive Fourier coefficients, at
every level and weight. Complex automorphisms preserve those pivots. -/
theorem pivot_cusp (N r : ℕ) [NeZero N] :
    ∃ (m : ℕ) (B : Basis (Fin m) ℂ (CuspSpace N r)) (p : Fin m → ℕ),
      (∀ f j, B.repr f j = cuspRows N r f (p j)) ∧
      ∀ i n, cuspRows N r (B i) n ∈ algs := by
  have : FiniteDimensional ℂ (CuspSpace N r) := Elliptic.finiteDim_CuspForm _ _
  let e (n : ℕ) : Dual ℂ (CuspSpace N r) := (LinearMap.proj n).comp (cuspRows N r)
  have hx (u) (hu : ∀ n, e n u = 0) : u = 0 := by
    apply cusp_rows_injective N r
    rw [map_zero]
    exact funext hu
  obtain ⟨B,p,hp⟩ := exists_basis_pivot e hx
  refine ⟨_,B,p,hp,fun i n => (Fields.fixed_iff_mem algs _).mp fun σ => ?_⟩
  obtain ⟨u,hu⟩ := conjugate_cusp σ.toRingEquiv (B i)
  have he (j) : e j u = σ (e j (B i)) := hu.1 (j+1)
  have hB : u = B i := by
    apply B.repr.injective
    ext j
    rw [hp,he,← hp]
    simp [Finsupp.single_apply]
  exact (he n).symm.trans (by rw [hB]; rfl)

variable [Fintype ι]

theorem cusp_basis_rows (B : Basis ι ℂ (CuspSpace N r)) (g : CuspSpace N r) (n : ℕ) :
    rows 1 (g : ℍ → ℂ) (n+1) = ∑ i, (B.repr g i) * cuspRows N r (B i) n := by
  rw [cusp_row]
  have he := congrArg (cuspRows N r) (B.sum_repr g)
  rw [map_sum] at he
  simpa only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul] using (congrFun he n).symm

theorem cusp_coordinates (B : Basis ι ℂ (CuspSpace N r))
    (hB : ∀ i n, cuspRows N r (B i) n ∈ algs)
    (hm : Maass N r F G) (hi : ∀ γ ∈ Gamma1 N, restrictH F ∣[-(r:ℤ)] γ = restrictH F)
    (c : CuspData 1 d F G) :
    ∃ (b : ℍ → ℂ) (g : CuspSpace N r),
      restrictH (bol r F) = b + (g : ℍ → ℂ) ∧
      MockCoefficients.expansion (polarField (-(r:ℤ)) (restrictH F))
        (sequence 1 d r F G) (fun n => rows 1 b (n+1)) (MockCoefficients.weight r)
        (fun n i => cuspRows N r (B i) n) (fun i => B.repr g i) ∧
      generated algs (sequence 1 d r F G) =
        generated (polarField (-(r:ℤ)) (restrictH F)) (fun i => B.repr g i) := by
  obtain ⟨b,g,_,_,he,hr⟩ := split_at_poles hm hi c
  have hl := le_polar (-(r:ℤ)) (restrictH F)
  have hx : MockCoefficients.expansion (polarField (-(r:ℤ)) (restrictH F))
      (sequence 1 d r F G) (fun n => rows 1 b (n+1)) (MockCoefficients.weight r)
      (fun n i => cuspRows N r (B i) n) (fun i => B.repr g i) := by
    refine ⟨fun n => (hr n).1,fun n => ?_,fun n => ?_,
      fun n i => hl (hB i n),fun n => ?_⟩
    · unfold MockCoefficients.weight
      exact pow_mem (add_mem (natCast_mem _ n) (one_mem _)) _
    · exact pow_ne_zero _ (by exact_mod_cast Nat.succ_ne_zero n)
    · rw [MockCoefficients.weight,(hr n).2,cusp_basis_rows B g n]
      exact congrArg (_ + ·) (Finset.sum_congr rfl (fun i _ => mul_comm _ _))
  exact ⟨b,g,he,hx,coefficient_field hl (field_le_coefficients (w := 1) hm (by simpa using c))
    (finite_inverse _ _ hx.2.2.2.1 (cusp_rows_independent B.linearIndependent)) hx⟩

end Arithmetic
end MockCoefficients
