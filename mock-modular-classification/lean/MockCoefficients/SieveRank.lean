module

public import MockCoefficients.SieveCharacter
public import MockCoefficients.SieveRows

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

open Density Filter
open scoped Topology

def primeZeros (r : ℕ) : Prop :=
  ∀ s : Weight.Newform r, ¬ CM s → Thin {p | Nat.Prime p ∧ s.a p = 0}

def densityClaims (a : ℕ → ℂ) (q b : ℕ) : Prop :=
  ∃ δ : ℝ, Tendsto (relativeFreq q b (transcends a)) atTop (𝓝 δ) ∧
    ((δ = 0 ∧ ∀ n, 0 < n → n ≡ b [MOD q] → IsAlgebraic ℚ (a (n-1))) ∨
      (0 < δ ∧ Abundant (along q b (transcends a))))

theorem rankClaims.density {a a' : ℕ → ℂ} {K : IntermediateField ℚ ℂ}
    {y : ActiveClass g → ℂ} (h : rankClaims K algs a a' g y)
    (hk : algs ≤ K) (hself : ∀ s : Weight.Newform r, SelfCM s → CM s)
    (hp : primeZeros r) {q : ℕ} (hq : 0 < q) (b : ℕ) :
    densityClaims a' q b := by
  let := Fintype.ofFinite (Copy r N)
  obtain ⟨inst,_,hy,c,B,_,hs,hb,_⟩ := h
  obtain ⟨A,D,hA,ha,hd,hr⟩ := twist_table (L := activeLabel g) hself
    (fun i j he => ((activeLabel_iff i j).mp he).1)
  obtain ⟨w,hw⟩ := sieve_rows D ha hd B hs
  have he : (fun n j => cuspRows N r (B j) n) =
      fun n => MockCoefficients.forms D.old (activeLabel g) w (n+1) :=
    funext fun n => funext (hw n)
  rw [he] at hb
  apply D.expansion_density w (fun _ h' => Nat.prime_of_mem_primeFactors h') hA _ hb
    (restrict_independence hk hy) hq b
  intro j
  rw [hr]
  exact hp _ (representative_noncm j.val)

end Eigenforms
end MockCoefficients
