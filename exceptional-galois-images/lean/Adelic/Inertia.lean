module

public import Adelic.Orders
public import Adelic.Separation
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section
noncomputable section
namespace Adelic

variable {Γ F : Type} [Group Γ] [Group F]

def measurement (D : Subgroup F) : ℕ × ℕ :=
  (Nat.card D,Nat.card (Subgroup.centralizer (D : Set F)))

theorem measurement_map (D : Subgroup F) (e : F ≃* F) :
    measurement (D.map e.toMonoidHom) = measurement D := by
  symm
  have h (a : F) : a ∈ Subgroup.centralizer (D : Set F) ↔
      e a ∈ Subgroup.centralizer (D.map e.toMonoidHom : Set F) := by
    rw [Subgroup.mem_centralizer_iff,Subgroup.mem_centralizer_iff]
    constructor
    · intro ha b hb₀
      obtain ⟨b,hb,rfl⟩ := Subgroup.mem_map.mp hb₀
      exact (map_mul e b a).symm.trans ((congrArg e (ha b hb)).trans (map_mul e a b))
    · intro ha b hb₀
      apply e.injective
      rw [map_mul,map_mul]
      exact ha _ (Subgroup.mem_map_of_mem _ hb₀)
  exact Prod.ext (Nat.card_congr (D.equivMapOfInjective e.toMonoidHom e.injective).toEquiv)
    (Nat.card_congr (e.toEquiv.subtypeEquiv h))

theorem same_measurement [IsSimpleGroup F] {f g : Γ →* F} (I : Subgroup Γ)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (he : f.ker = g.ker) :
    measurement (I.map f) = measurement (I.map g) := by
  obtain ⟨e,he'⟩ := graph_of_le f g hf hg he.ge
  have h : f = e.toMonoidHom.comp g := MonoidHom.ext he'
  rw [h,← Subgroup.map_map,measurement_map]

theorem cyclic_card [Finite F] (u : F) : Nat.card (Subgroup.zpowers u) = orderOf u := by
  let _ := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card,Fintype.card_zpowers]

theorem cyclic_power [Finite F] (u : F) {m : ℕ} (hm : (orderOf u).Coprime m) :
    Subgroup.zpowers (u^m) = Subgroup.zpowers u := by
  apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr
    ((Subgroup.zpowers u).pow_mem (Subgroup.mem_zpowers u) _))
  rw [cyclic_card,cyclic_card,hm.orderOf_pow]

/-- Uniform bounds on the two horizontal centralizers, supplied separately
from the transport of inertia along a section. -/
structure Loops (F : Type) [Group F] (v : Place) (C : ℕ) where
  u : Branch → F
  even : Even (orderOf (u .zero))
  regular : orderOf (u .one) = v.p
  other : orderOf (u .infty) = v.p
  upper : (measurement (Subgroup.zpowers (u .one))).2 ≤ C*v.p^v.kind.rank
  lower : v.p^(v.kind.rank+1) ≤ C*(measurement (Subgroup.zpowers (u .infty))).2

variable {v : Place} {C S : ℕ}

def Transport (D : Subgroup F) (u : F) (m : ℕ) : Prop :=
  ∃ e : F ≃* F, D = (Subgroup.zpowers (u^m)).map e.toMonoidHom

theorem Transport.measure [Finite F] {D : Subgroup F} {u : F} {m : ℕ}
    (h : Transport D u m) (hm : (orderOf u).Coprime m) :
    measurement D = measurement (Subgroup.zpowers u) := by
  obtain ⟨e,rfl⟩ := h
  rw [cyclic_power u hm,measurement_map]

/-- Unramified away from the three sections and cyclic transport at
contact order given by the valuation. -/
def Contact (I : ℕ → Subgroup Γ) (t : Loops F v C) (S : ℕ) (x : ℚ) (f : Γ →* F) : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ v.p → ¬p ∣ S →
    ((∀ i, ¬p ∣ size x i) → (I p).map f = ⊥) ∧
    ∀ i, p ∣ size x i → Transport ((I p).map f) (t.u i) ((size x i).factorization p)

namespace Loops
variable [Finite F] (t : Loops F v C)

def label (i : Branch) := measurement (Subgroup.zpowers (t.u i))

omit [Finite F] in
theorem distinct (hc : C^2 < v.p) : (t.label .one).2 < (t.label .infty).2 := by
  by_contra! h
  have h₁ := t.lower.trans (Nat.mul_le_mul_left _ (h.trans t.upper))
  rw [pow_succ,← mul_assoc,← sq,mul_comm (C^2)] at h₁
  exact (Nat.mul_lt_mul_of_pos_left hc (Nat.pow_pos v.prime.pos)).not_ge h₁

theorem zero_diff (hp : 2 < v.p) : (t.label .zero).1 ≠ v.p := by
  change Nat.card (Subgroup.zpowers _) ≠ _
  rw [cyclic_card]
  have he := Nat.even_iff.mp t.even
  have ho := v.prime.eq_two_or_odd
  omega

theorem inj (hp : 2 < v.p) (hc : C^2 < v.p) : Function.Injective t.label := by
  have h₀ := t.zero_diff hp
  have h₁ : (t.label .one).1 = v.p := (cyclic_card _).trans t.regular
  have h₂ : (t.label .infty).1 = v.p := (cyclic_card _).trans t.other
  have ht := t.distinct hc
  intro i j h
  have ha := congrArg Prod.fst h
  have hb := congrArg Prod.snd h
  cases i <;> cases j <;> first | rfl | omega

theorem nontrivial (i : Branch) : (t.label i).1 ≠ 1 := by
  change Nat.card (Subgroup.zpowers _) ≠ _
  rw [cyclic_card]
  cases i with
  | zero =>
    have := Nat.even_iff.mp t.even
    omega
  | one => rw [t.regular]; exact v.prime.ne_one
  | infty => rw [t.other]; exact v.prime.ne_one

end Loops

namespace Contact
variable [Finite F] {I : ℕ → Subgroup Γ} {t : Loops F v C} {x y : ℚ}
    {f g : Γ →* F} {p : ℕ}

theorem read (h : Contact I t S x f) (hx : Valid x) (hp : p.Prime)
    (hn : p ≠ v.p) (ho : Ordinary S x p) (i : Branch) (hi : p ∣ size x i) :
    measurement ((I p).map f) = t.label i := by
  have hv : (size x i).factorization p = 1 :=
    le_antisymm (ho.2 i) (hp.factorization_pos_of_dvd (hx i).ne' hi)
  have ht := (h p hp hn ho.1).2 i hi
  rw [hv] at ht
  exact ht.measure (Nat.coprime_one_right _)

theorem transfer (hy : Contact I t S y g) (hv : Valid y) (hp : p.Prime) (hn : p ≠ v.p)
    (ho : Ordinary S y p) (hl : 2 < v.p) (hc : C^2 < v.p)
    {i : Branch} (he : measurement ((I p).map g) = t.label i) : p ∣ size y i := by
  by_cases hh : ∃ j, p ∣ size y j
  · obtain ⟨j,hj⟩ := hh
    have : i = j := t.inj hl hc (he.symm.trans (hy.read hv hp hn ho j hj))
    exact this.symm ▸ hj
  push Not at hh
  apply False.elim
  apply t.nontrivial i
  rw [← he,(hy p hp hn ho.1).1 hh]
  exact Subgroup.card_bot

theorem matching [IsSimpleGroup F] (hf : Function.Surjective f) (hg : Function.Surjective g)
    (he : f.ker = g.ker) (hx : Contact I t S x f) (hy : Contact I t S y g)
    (hx' : Valid x) (hy' : Valid y) (hl : 2 < v.p) (hc : C^2 < v.p) :
    Matches S v.p x y := by
  intro p hp hn hu hw i
  have hm := same_measurement (I p) hf hg he
  exact ⟨fun hi => hy.transfer hy' hp hn hw hl hc (hm.symm.trans (hx.read hx' hp hn hu i hi)),
    fun hi => hx.transfer hx' hp hn hu hl hc (hm.trans (hy.read hy' hp hn hw i hi))⟩

end Contact
end Adelic
