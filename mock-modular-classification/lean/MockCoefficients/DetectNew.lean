module

public import MockCoefficients.NewCopies

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Eigenforms
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
open Finset Filter UpperHalfPlane
open scoped Classical ComplexConjugate ModularForm Modular
variable {r M N : ℕ}

variable [NeZero N] {f : Forms r N}

/-- A new form cannot be supported entirely on multiples of the excluded
prime in any progression of modulus prime to that prime. -/
theorem remove_prime {p d : ℕ} [NeZero d] (hp : p.Prime) (hn : p ∣ N)
    (hd : p.Coprime d) (hf : IsNew r N f) {a : ℕ}
    (h : ∀ n : ℕ, (n : ZMod d) = a → ¬ p ∣ n → coeff f n = 0) :
    coeff f a = 0 := by
  let x : ZMod d := a
  have hua : NewAt r N p f := hf p hp hn
  have hu := hua.raise (invAt f) (NeZero.pos N) hn (NeZero.pos (d^2)) (hd.pow_right 2)
  have hdv := dvd_mul_of_dvd_left hn (d^2)
  obtain ⟨g,hg⟩ := lower_of_supported hp hdv (pick x f) (by
    intro n he
    rw [coeff_pick]
    split
    · exact h _ ‹_› he
    rfl)
  have e := ((newAt_iff (of_gamma1 f) (NeZero.pos (N*d^2)) hdv).mp hu).2 g
  rw [← hg, coe_pick, pairing_select (of_gamma1 f) (hasQ f)] at e
  by_contra hne
  exact (hasQ f).select_ne_zero (wt r) x rfl hne
    (pairing_definite ((of_gamma1 f).select x) e)

/-- The coefficients prime to the level detect the entire new subspace,
including forms whose first coefficient vanishes. -/
theorem detect_new (hf : IsNew r N f)
    (h : ∀ n : ℕ, 0 < n → n.Coprime N → coeff f n = 0) : f = 0 := by
  suffices ∀ m : ℕ, m ∣ N →
      (∀ n : ℕ, 0 < n → n.Coprime m → coeff f n = 0) → f = 0 from this N dvd_rfl h
  clear h
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm he
    have hm' := Nat.pos_of_dvd_of_pos hm (NeZero.pos _)
    by_cases hone : m = 1
    · subst m
      apply Weight.coeff_ext
      intro n hn
      rw [he n hn (Nat.coprime_one_right _)]
      exact (map_zero (coeffLinear r N n)).symm
    obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd hone
    obtain ⟨e,d,hd,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm'.ne' p hp.ne_one
    have he' : e ≠ 0 := by
      rintro rfl
      simp only [pow_zero,one_mul] at hpm
      exact hd hpm
    have hd' := Nat.pos_of_mul_pos_left hm'
    let : NeZero d := ⟨hd'.ne'⟩
    apply ih d (lt_mul_of_one_lt_left hd' (one_lt_pow₀ hp.one_lt he')) ((dvd_mul_left ..).trans hm)
    intro a _ ha
    apply remove_prime hp (hpm.trans hm) (hp.coprime_iff_not_dvd.mpr hd) hf
    intro n heq hn
    have hnd : n.Coprime d := (ZMod.isUnit_iff_coprime ..).mp (heq.symm ▸
      (ZMod.isUnit_iff_coprime ..).mpr ha)
    exact he n (Nat.pos_of_ne_zero fun h0 => hn (h0.symm ▸ dvd_zero p))
      (((hp.coprime_iff_not_dvd.mpr hn).pow_left e).mul_left hnd.symm).symm

end Eigenforms
end MockCoefficients
