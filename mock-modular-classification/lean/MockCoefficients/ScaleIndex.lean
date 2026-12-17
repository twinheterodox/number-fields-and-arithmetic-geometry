module

public import MockCoefficients.NewformCase

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Eigenforms
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
open Finset Filter UpperHalfPlane
open scoped Classical ComplexConjugate ModularForm Modular
variable {r M N : ℕ}

open Arithmetic Jet Arcs Coordinates
variable {d : ℕ} {G : ℂ → ℂ}
variable [NeZero N] [NeZero M] {g : CuspSpace N r}

def Copy.inflate (hn : N*d ∣ M) (i : Copy r N) : Copy r M :=
  ⟨i.f,i.d*d,by rw [← mul_assoc]; exact (Nat.mul_dvd_mul i.dvd (dvd_refl d)).trans hn⟩

omit [NeZero N] [NeZero M] in
theorem Copy.inflate_injective (hn : N*d ∣ M) (hd : 0 < d) :
    Function.Injective (Copy.inflate (r := r) hn) := by
  intro i j he
  exact Copy.ext (congrArg (fun k : Copy r M => k.f) he)
    (mul_left_injective₀ hd.ne' (congrArg (fun k : Copy r M => k.d) he))

def inflateForm (hn : N*d ∣ M) (r : ℕ) : CuspSpace N r →ₗ[ℂ] CuspSpace M r :=
  (eigenBasis N r).constr ℂ (fun i => eigenBasis M r (i.inflate hn))

theorem inflate_basis (hn : N*d ∣ M) (i : Copy r N) :
    inflateForm hn r (eigenBasis N r i) = eigenBasis M r (i.inflate hn) := by
  simp [inflateForm]

theorem inflate_eval (hn : N*d ∣ M) (hd : 0 < d) (g : CuspSpace N r) :
    (inflateForm hn r g : ℍ → ℂ) = oldAt d g := by
  let := Fintype.ofFinite (Copy r N)
  have he (i : Copy r N) : cuspFun M r (inflateForm hn r (eigenBasis N r i)) =
      oldAt d (eigenBasis N r i) := by
    rw [inflate_basis]
    change (eigenBasis M r (i.inflate hn) : ℍ → ℂ) = _
    rw [eigenBasis_apply,eigenBasis_apply,funext (i.inflate hn).eval,funext i.eval]
    exact (oldAt_twice hd i.pos i.f).symm
  change cuspFun M r (inflateForm hn r g) = oldAt d (cuspFun N r g)
  rw [← (eigenBasis N r).sum_repr g]
  funext z
  simp only [map_sum,map_smul,he,Finset.sum_apply,Pi.smul_apply,oldAt]
  rfl

theorem inflate_coeff (hn : N*d ∣ M) (hd : 0 < d) (g : CuspSpace N r) (i : Copy r N) :
    (eigenBasis M r).repr (inflateForm hn r g) (i.inflate hn) =
      (eigenBasis N r).repr g i := by
  let := Fintype.ofFinite (Copy r N)
  conv_lhs => rw [← (eigenBasis N r).sum_repr g]
  rw [map_sum,map_sum,Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single_of_mem i (mem_univ i)]
  · simp [inflate_basis]
  intro j _ hji
  have hj := (Copy.inflate_injective hn hd).ne hji
  simp [inflate_basis,Ne.symm hj]

theorem inflate_other (hn : N*d ∣ M) (g : CuspSpace N r) (j : Copy r M)
    (hj : ∀ i : Copy r N, i.inflate hn ≠ j) :
    (eigenBasis M r).repr (inflateForm hn r g) j = 0 := by
  let := Fintype.ofFinite (Copy r N)
  rw [← (eigenBasis N r).sum_repr g,map_sum,map_sum,Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i _ => by
    simp [inflate_basis,Ne.symm (hj i)]

end Eigenforms
end MockCoefficients
