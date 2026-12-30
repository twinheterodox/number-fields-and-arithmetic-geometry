module

public import Adelic.Weights
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section
noncomputable section
namespace Adelic
open Finset

/-- Avoid finitely many rational hyperplanes by an integral cocharacter. -/
theorem avoid {J : Type} (s : Finset (J → ℤ)) :
    ∃ f : (J → ℤ) →+ ℤ, ∀ x ∈ s, x ≠ 0 → f x ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨f,hf⟩ := ih
    by_cases hx : x = 0
    · exact ⟨f,by simpa [hx] using hf⟩
    obtain ⟨j,hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
    let e := Pi.evalAddMonoidHom (fun _ : J => ℤ) j
    let b := fun y : J → ℤ => {m : ℤ | y ≠ 0 ∧ f y + m * e y = 0}
    have hb : ∀ y ∈ insert x s, (b y).Finite := by
      intro y hy
      apply Set.Subsingleton.finite
      intro m hm n hn
      have hm' := hm.2
      have hn' := hn.2
      have he : e y ≠ 0 := by
        intro h
        rw [h,mul_zero,add_zero] at hm'
        rcases mem_insert.mp hy with rfl|hy
        · exact hj h
        exact hf y hy hm.1 hm'
      exact mul_right_cancel₀ he (add_left_cancel (hm'.trans hn'.symm))
    obtain ⟨m,hm⟩ := ((insert x s).finite_toSet.biUnion (t := b) hb).exists_notMem
    refine ⟨f + m • e,fun y hy h hy' => hm ?_⟩
    refine Set.mem_biUnion hy ⟨h,?_⟩
    simpa only [AddMonoidHom.add_apply,AddMonoidHom.smul_apply,zsmul_eq_mul,Int.cast_id] using hy'

variable {J I k : Type} [Fintype I] [Field k] {B : ℕ}

def evaluate (g : kˣ) (f : (J → ℤ) →+ ℤ) : Eval (J → ℤ) k where
  toFun a := g ^ f a.toAdd
  map_one' := by simp
  map_mul' a b := by simp [zpow_add]

theorem avoid_weights (w : I → J → ℤ) (hB : 0 < B) :
    ∃ P : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], P < p →
      ∃ t : Eval (J → ℤ) (ZMod p), Tests w t B := by
  classical
  let s := (univ.image (fun z : I × I => w z.1 - w z.2)) ∪
    (univ.image (fun a : Finset I => ∑ i ∈ a, w i))
  obtain ⟨f,hf⟩ := avoid s
  let m := fun x => (f x * (B:ℤ)).natAbs
  refine ⟨s.sup m + 1,?_⟩
  intro p inst hp
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hg
  have kills : ∀ a ∈ s, (g ^ f a)^B = 1 → a = 0 := by
    intro a ha hz
    by_contra h
    have hne : 0 < m a := Int.natAbs_pos.mpr (mul_ne_zero (hf a ha h) (by positivity))
    have hle := le_sup (f := m) ha
    rw [← zpow_natCast,← zpow_mul,← orderOf_dvd_iff_zpow_eq_one,hg,Int.natCast_dvd] at hz
    have hl : p-1 ≤ m a := Nat.le_of_dvd hne hz
    omega
  refine ⟨evaluate g f,?_,?_⟩
  · intro i j h
    have he : g ^ f (w i) = g ^ f (w j) := Units.ext h
    apply sub_eq_zero.mp
    apply kills _ (mem_union_left _ (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩))
    rw [map_sub,zpow_sub,he,mul_inv_cancel,one_pow]
  · intro a h
    apply kills _ (mem_union_right _ (mem_image.mpr ⟨a,mem_univ _,rfl⟩))
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_one]
    exact h

end Adelic
