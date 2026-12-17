module

public import MockCoefficients.JointClasses
public import MockCoefficients.ExpansionDensity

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
variable [NeZero N] {g : CuspSpace N r}
variable {L : Copy r N → Option (ActiveClass g)}

theorem periodic_twist (hself : ∀ s : Weight.Newform r, SelfCM s → CM s)
    (hl : ∀ i j, L i = some j → Twisted i.f (representative j.val)) (i : Copy r N) :
    ∃ D : ℕ, ∃ χ : ℕ → ℂ, 0 < D ∧ (∀ m n, m ≡ n [MOD D] → χ m = χ n) ∧
      ∀ j, L i = some j → ∀ n : ℕ, n.Coprime D →
        i.f.a n = χ n * (representative j.val).a n := by
  cases h : L i with
  | none => exact ⟨1,fun _ => 0,one_pos,fun _ _ _ => rfl,by simp⟩
  | some j =>
    obtain ⟨m,hm,χ,ht⟩ := (hl i j h).symm
    obtain ⟨D,hD,hd,ha⟩ := TwistBy.good_indices (s := representative j.val) (t := i.f) (χ := χ) ht
      (fun hs => representative_noncm j.val (hself (representative j.val) hs))
    refine ⟨D,fun n => χ n,NeZero.pos D,fun n k he => ?_,?_⟩
    · exact congrArg χ ((ZMod.natCast_eq_natCast_iff n k m).mpr (he.of_dvd hd))
    · intro k hk
      cases Option.some.inj hk
      exact ha

theorem prime_support {m t : ℕ} (ht : 0 < t) (hm : m ∣ t) :
    Density.supported t.primeFactors m := by
  intro p hp hd
  exact (Nat.mem_primeFactors_of_ne_zero ht.ne').mpr ⟨hp,hd.trans hm⟩

variable [Fintype (Copy r N)]

theorem twist_table (hself : ∀ s : Weight.Newform r, SelfCM s → CM s)
    (hl : ∀ i j, L i = some j → Twisted i.f (representative j.val)) :
    ∃ A : ℕ, ∃ D : Density.TwistData A.primeFactors A L,
      0 < A ∧ (∀ i, D.a i = coeffs i.f) ∧ (∀ i, D.d i = i.d) ∧
      ∀ j, D.rep j = coeffs (representative j.val) := by
  choose b χ hb hc ht using periodic_twist hself hl
  let A := N * ∏ i, b i
  have hA : 0 < A := mul_pos (NeZero.pos N) (Finset.prod_pos fun i _ => hb i)
  have hm (i) : b i ∣ A :=
    (Finset.dvd_prod_of_mem b (mem_univ i)).trans (dvd_mul_left ..)
  have hv (i : Copy r N) : Density.supported A.primeFactors i.d :=
    prime_support hA (i.divides.trans (dvd_mul_right ..))
  have hw (i : Copy r N) (n : ℕ) (hn : Density.away A.primeFactors n) : n.Coprime (b i) :=
    ((prime_support hA (hm i)).coprime hn).symm
  exact ⟨A,⟨fun i => coeffs i.f,Copy.d,fun j => coeffs (representative j.val),χ,
    fun i => multiplicative i.f,fun j => multiplicative _,hv,
    fun i x y he => hc i x y (he.of_dvd (hm i)),
    fun i j he n _ hn => ht i j he n (hw i n hn)⟩,hA,
    fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

end Eigenforms
end MockCoefficients
