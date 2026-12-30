module

public import Adelic.Integral

@[expose] public section
noncomputable section
namespace Adelic

variable {L R : ℕ} {w : Weights} {v : Above L} {F : Type} [Group F]
  {Z : RootData w v F} {Y : GroupInput Z R}

structure Horizontal (Y : GroupInput Z R) where
  u : Branch → F
  M : Type
  [ring : Ring M]
  [charM : CharP M v.val.p]
  j : F →* M
  faithful : Function.Injective j
  survives : u .zero ^ v.val.p ≠ 1
  square : (j (u .zero ^ 2) - 1) ^ v.val.p = 0
  unipotent : ∀ i, i ≠ .zero → u i ≠ 1 ∧ (j (u i) - 1) ^ v.val.p = 0
  regular : Y.data.central (Y.curves.i (u .one)) = v.val.kind.rank
  singular : v.val.kind.rank < Y.data.central (Y.curves.i (u .infty))

namespace Horizontal
attribute [instance] ring charM
variable (h : Horizontal Y)

theorem killed (x : F) (hx : (h.j x - 1)^v.val.p = 0) : x^v.val.p = 1 := by
  let : Fact v.val.p.Prime := ⟨v.val.prime⟩
  rw [sub_pow_char_of_commute _ (Commute.one_right _),one_pow,sub_eq_zero,← map_pow,
    ← map_one h.j] at hx
  exact h.faithful hx

theorem divides (i : Branch) : orderOf (h.u i) ∣ 2 * v.val.p := by
  apply orderOf_dvd_of_pow_eq_one
  by_cases hi : i = .zero
  · rw [hi,pow_mul]
    exact h.killed _ h.square
  · rw [mul_comm,pow_mul,h.killed _ (h.unipotent i hi).2,one_pow]

theorem exact_order (i : Branch) (hi : i ≠ .zero) : orderOf (h.u i) = v.val.p := by
  let : Fact v.val.p.Prime := ⟨v.val.prime⟩
  exact orderOf_eq_prime (h.killed _ (h.unipotent i hi).2) (h.unipotent i hi).1

def loops : Loops F v.val R where
  u := h.u
  even := by
    by_contra hn
    have hd := (Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp hn)).dvd_of_dvd_mul_left
      (h.divides .zero)
    apply h.survives
    obtain ⟨k,hk⟩ := hd
    rw [hk,pow_mul,pow_orderOf_eq_one,one_pow]
  regular := h.exact_order _ (by decide)
  other := h.exact_order _ (by decide)
  upper := by
    have hu := Y.estimates.upper (h.u .one)
    rwa [h.regular] at hu
  lower := (Nat.pow_le_pow_right v.val.prime.pos h.singular).trans (Y.estimates.lower _)

end Horizontal

variable {Γ : Type} [Group Γ] {I : Subgroup Γ} {f : Γ →* F} {u : F} {n : ℕ}

/-- The strict-local root map, with its horizontal generator and pullback
on a trait. The kernel condition is the splitting over the root ring. -/
structure RootCover (I : Subgroup Γ) (f : Γ →* F) (u : F) (n : ℕ) where
  P : Type
  [pg : Group P]
  D : Type
  [dg : Group D]
  deck : P →* D
  mon : P →* F
  hor : P
  e : F ≃* F
  generator : mon hor = e u
  split : deck.ker ≤ mon.ker
  pull : I →* P
  section_eq : ∀ x : I, mon (pull x) = f x
  kummer : (deck.comp pull).range = Subgroup.zpowers (deck hor ^ n)

attribute [instance] RootCover.pg RootCover.dg

theorem RootCover.transport (c : RootCover I f u n) : Transport (I.map f) u n := by
  refine ⟨c.e,?_⟩
  rw [MonoidHom.map_zpowers]
  have lift (x : I) (z : ℤ) (h : (c.deck c.hor ^ n)^z = c.deck (c.pull x)) :
      (c.e.toMonoidHom (u ^ n))^z = f x := by
    rw [map_pow, MulEquiv.coe_toMonoidHom,← c.generator,← map_pow,← map_zpow,← c.section_eq]
    apply (c.mon.eq_iff).mpr
    apply c.split
    rw [← c.deck.eq_iff,map_zpow,map_pow]
    exact h
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hm : c.deck (c.pull ⟨x,hx⟩) ∈ (c.deck.comp c.pull).range := ⟨⟨x,hx⟩,rfl⟩
    rw [c.kummer,Subgroup.mem_zpowers_iff] at hm
    obtain ⟨z,hz⟩ := hm
    exact Subgroup.mem_zpowers_iff.mpr ⟨z,lift ⟨x,hx⟩ z hz⟩
  · intro hy
    obtain ⟨z,rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    have hm : (c.deck c.hor ^ n)^z ∈ Subgroup.zpowers (c.deck c.hor ^ n) :=
      Subgroup.mem_zpowers_iff.mpr ⟨z,rfl⟩
    rw [← c.kummer] at hm
    obtain ⟨x,hx⟩ := hm
    exact Subgroup.mem_map.mpr ⟨x,x.property,(lift x z hx.symm).symm⟩

end Adelic
