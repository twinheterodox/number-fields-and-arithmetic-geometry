module

public import OnoSums.Twists

@[expose] public section
noncomputable section
namespace OnoSums

open IntermediateField

def gen {I : Type} (x : I → ℂ) := IntermediateField.adjoin A (Set.range x)

theorem gen_le {I : Type} {x : I → ℂ} {E : IntermediateField A ℂ} :
    gen x ≤ E ↔ ∀ i, x i ∈ E := by
  rw [gen,IntermediateField.adjoin_le_iff,Set.range_subset_iff]
  rfl

theorem in_gen {I : Type} (x : I → ℂ) (i : I) : x i ∈ gen x := gen_le.mp le_rfl i

theorem scale_mem (E : IntermediateField A ℂ) {c : A} (hc : c ≠ 0) (z : ℂ) :
    (c : ℂ) * z ∈ E ↔ z ∈ E := by
  refine ⟨fun h => ?_,fun h => E.mul_mem (alg_mem _ c) h⟩
  have he := E.div_mem h (alg_mem E c)
  rwa [mul_div_cancel_left₀ _ (show (c : ℂ) ≠ 0 from fun e => hc (Subtype.ext e))] at he

theorem pow_gcd (E : IntermediateField A ℂ) {x : ℂ} (hx : x ≠ 0)
    {m n : ℕ} (hm : x ^ m ∈ E) (hn : x ^ n ∈ E) : x ^ Nat.gcd m n ∈ E := by
  rw [← zpow_natCast,Nat.gcd_eq_gcd_ab,zpow_add₀ hx,zpow_mul,zpow_mul,
    zpow_natCast,zpow_natCast]
  exact E.mul_mem (E.toSubfield.zpow_mem hm _) (E.toSubfield.zpow_mem hn _)

theorem gcd_power {I : Type} (E : IntermediateField A ℂ) {x : ℂ} (hx : x ≠ 0)
    (s : Finset I) (f : I → ℕ) :
    x ^ s.gcd f ∈ E ↔ ∀ i ∈ s, x ^ f i ∈ E := by
  classical
  constructor
  · intro h i hi
    obtain ⟨b,hb⟩ := Finset.gcd_dvd (f := f) hi
    rw [hb,pow_mul]
    exact E.toSubalgebra.pow_mem h _
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    intro h
    rw [Finset.gcd_insert]
    exact pow_gcd E hx (h i (Finset.mem_insert_self ..))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

variable {I J : Type} [Fintype I] [DecidableEq J]

def commonPower (lab : I → J) (f : I → ℕ) (j : J) :=
  (Finset.univ.filter (fun i => lab i = j)).gcd f

def generators (lab : I → J) (f : I → ℕ) (x : J → ℂ) (j : J) :=
  x j ^ commonPower lab f j

theorem powers_le {lab : I → J} {f : I → ℕ} {x : J → ℂ} (hx : ∀ j, x j ≠ 0)
    (E : IntermediateField A ℂ) :
    gen (generators lab f x) ≤ E ↔ ∀ i, x (lab i) ^ f i ∈ E := by
  simp only [gen_le,generators,commonPower,gcd_power E (hx _),Finset.mem_filter,
    Finset.mem_univ,true_and]
  exact ⟨fun h i => h _ i rfl,fun h j i he => he ▸ h i⟩

end OnoSums
