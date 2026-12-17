module

public import MockCoefficients.Oldforms
public import MockCoefficients.Abundant

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


namespace Density
open scoped Classical Topology
open Filter

variable {n m q A : ℕ} {B : Set ℕ} {S : Finset ℕ}

def along (q r : ℕ) (P : ℕ → Prop) (n : ℕ) := n ≡ r [MOD q] ∧ P n

theorem coprime_one (h : m ≡ 1 [MOD n]) : Nat.Coprime n m :=
  Nat.coprime_of_dvd fun _ hp hd hm => hp.not_dvd_one ((h.dvd_iff hd).mp hm)

theorem powers_gt (d : ℕ) (hd : d ∈ powers) : 1 < d := by
  rcases hd with ⟨⟨k,l⟩,rfl⟩
  exact one_lt_pow₀ (show 1 < k + 2 by omega) (show l + 2 ≠ 0 by omega)

theorem nonzero_sifted {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative)
    (hB : ∀ p, Nat.Prime p → p ∉ S → p ∉ B → f p ≠ 0)
    (hm : 0 < m) (h : ∀ d ∈ tests S B, ¬ d ∣ m) : f m ≠ 0 := by
  apply (mult_ne hf hm).mpr
  intro p hp
  by_cases hv : m.factorization p = 0
  · simp [hv,hf.map_one]
  have hn : ¬(p ∈ S ∨ p ∈ B ∨ 2 ≤ m.factorization p) :=
    fun hx => h _ (pow_test hp (Nat.pos_of_ne_zero hv) hx)
      ((hp.pow_dvd_iff_le_factorization hm.ne').mpr le_rfl)
  push Not at hn
  have hv' : m.factorization p = 1 := by omega
  rw [hv',pow_one]
  exact hB p hp hn.1 hn.2.1

namespace TwistData
variable {ι J : Type} [Fintype ι] {L : ι → Option J}
    (D : TwistData S A L) (w : ι → ℂ)

theorem often (hs : ∀ p ∈ S, Nat.Prime p) (ha : 0 < A)
    (hb : ∀ p ∈ B, 1 < p) (ht : Thin B)
    (hf : ∀ j p, Nat.Prime p → p ∉ S → p ∉ B → D.rep j p ≠ 0)
    {r : ℕ} (hq : 0 < q) (hn : 0 < n) (hr : n ≡ r [MOD q])
    {j : J} (hj : forms D.old L w n j ≠ 0) :
    Abundant (along q r (fun k => forms D.old L w k j ≠ 0)) := by
  have tt : Thin (tests S B) := ((thin_finset S).union ht).union thin_powers
  have hp : ∀ d ∈ tests S B, 1 < d := by
    rintro d ((h|h)|h)
    · exact (hs _ h).one_lt
    · exact hb _ h
    exact powers_gt d h
  apply tt.transport hp (show 0 < q*A*n by positivity) hn
  intro m hm hc he
  have hu := coprime_one (hc.of_mul_left (q*A))
  have hc' := hc.of_dvd (dvd_mul_right (q*A) n)
  have hq' : n*m ≡ n [MOD q] := by
    simpa only [mul_one] using (hc'.of_dvd (dvd_mul_right q A)).mul_left n
  refine ⟨hq'.trans hr,?_⟩
  have hms : away S m := fun p h => he p (Or.inl (Or.inl h))
  change forms D.old L w (n*m) j ≠ 0
  rw [D.transport w hs j hm hms hu (hc'.of_mul_left q)]
  exact mul_ne_zero hj (nonzero_sifted (D.rep_mult j) (hf j) hm he)

end TwistData
end Density


namespace Density
open scoped Classical Topology
open Filter

variable {q A : ℕ} {B : Set ℕ} {S : Finset ℕ} {P Q : ℕ → Prop}

theorem Approx.congr_pos (h : Approx P) (he : ∀ n, 0 < n → (P n ↔ Q n)) :
    Approx Q := by
  have ef : freq P = freq Q := by
    funext X
    unfold freq count
    congr 1
    exact sum_congr rfl fun i _ => by simp only [he (i+1) (Nat.succ_pos i)]
  unfold Approx at *
  rwa [← ef]

def relativeFreq (q r : ℕ) (P : ℕ → Prop) (X : ℕ) : ℝ :=
  count (along q r P) X / count (fun n => n ≡ r [MOD q]) X

theorem progression_limit {r : ℕ} (hq : 0 < q) (hp : Approx (along q r P)) :
    ∃ δ : ℝ, Tendsto (relativeFreq q r P) atTop (𝓝 δ) := by
  have per : Periodic (fun n => n ≡ r [MOD q]) q := by
    intro n
    simp only [Nat.ModEq,Nat.add_mod_right]
  apply hp.relative per hq
  by_cases hz : r % q = 0
  · exact ⟨q,hq,le_rfl,show q % q = r % q by rw [hz,Nat.mod_self]⟩
  exact ⟨r % q,Nat.pos_of_ne_zero hz,(Nat.mod_lt _ hq).le,Nat.mod_mod _ _⟩

theorem relative_positive {r : ℕ} {δ : ℝ} (ht : Tendsto (relativeFreq q r P) atTop (𝓝 δ))
    (ha : Abundant (along q r P)) : 0 < δ := by
  obtain ⟨c,hc,h⟩ := ha.relative (Q := fun n => n ≡ r [MOD q]) fun _ _ h => h.1
  exact hc.trans_le (ge_of_tendsto ht h)

namespace TwistData
variable {ι J : Type} [Fintype ι] {L : ι → Option J}
    (D : TwistData S A L) (w : ι → ℂ)

theorem approximation (hs : ∀ p ∈ S, Nat.Prime p) (ha : 0 < A)
    (hb : ∀ p ∈ B, 1 < p) (ht : Thin B)
    (hf : ∀ j p, Nat.Prime p → p ∉ S → p ∉ B → D.rep j p ≠ 0)
    (hp : ∀ n, 0 < n → (P n ↔ ∃ j, forms D.old L w n j ≠ 0))
    (hq : 0 < q) (r : ℕ) : Approx (along q r P) := by
  have h := class_approx (F := fun j => ⇑(D.rep j)) (C := D.adjust w)
    ha hs (fun p e => Nat.zero_lt_of_lt (hb p e)) ht
    (fun j => by simp [(D.rep_mult j).map_one]) hf
    (fun j u _ _ => D.adjust_period w j u) r hq
  refine h.congr_pos fun n hn => and_congr Iff.rfl ?_
  rw [hp n hn]
  exact exists_congr fun j => (D.class_ne w hs j hn).symm

theorem dichotomy (hs : ∀ p ∈ S, Nat.Prime p) (ha : 0 < A)
    (hb : ∀ p ∈ B, 1 < p) (ht : Thin B)
    (hf : ∀ j p, Nat.Prime p → p ∉ S → p ∉ B → D.rep j p ≠ 0)
    (hp : ∀ n, 0 < n → (P n ↔ ∃ j, forms D.old L w n j ≠ 0))
    (hq : 0 < q) (r : ℕ) :
    ∃ δ : ℝ, Tendsto (relativeFreq q r P) atTop (𝓝 δ) ∧
      ((δ = 0 ∧ ∀ n, 0 < n → n ≡ r [MOD q] → ¬P n) ∨
        (0 < δ ∧ Abundant (along q r P))) := by
  by_cases he : ∃ n, 0 < n ∧ n ≡ r [MOD q] ∧ P n
  · obtain ⟨n,hn,hr,hp'⟩ := he
    obtain ⟨j,hj⟩ := (hp _ hn).mp hp'
    have hu : Abundant (along q r P) :=
      (D.often w hs ha hb ht hf hq hn hr hj).mono fun m hm hm' =>
        ⟨hm'.1,(hp _ hm).mpr ⟨j,hm'.2⟩⟩
    obtain ⟨δ,hδ⟩ := progression_limit hq (D.approximation w hs ha hb ht hf hp hq r)
    exact ⟨δ,hδ,Or.inr ⟨relative_positive hδ hu,hu⟩⟩
  push Not at he
  refine ⟨0,?_,Or.inl ⟨rfl,he⟩⟩
  have hz (i : ℕ) : ¬along q r P (i+1) := fun h => he _ (Nat.succ_pos _) h.1 h.2
  refine tendsto_const_nhds.congr fun X => ?_
  simp [relativeFreq,count,hz]

end TwistData
end Density

end MockCoefficients
