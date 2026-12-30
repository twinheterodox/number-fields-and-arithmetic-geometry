module

public import Adelic.Actions

@[expose] public section
noncomputable section
namespace Adelic

variable {b : Marking} {w : Weights} {R L S B : ℕ} {v : Above L}
  {P : Models b w R L} {a : Actions P} {I : ℕ → Subgroup GQ}
  {G : ℕ → Prop} {Fr : ℚ → ℕ → GQ → Prop}

def vertical (a : Actions P) (v : Above L) (J : Subgroup (P v).U.PiG) :=
  J ≤ ((P v).r.comp (a v).f).ker

theorem kill_vertical (a : Actions P) (v : Above L) (J : Subgroup (P v).U.PiG)
    (h : ∀ x ∈ J, ∀ y, Commute ((P v).U.lin x) ((P v).U.j y)) : vertical a v J := by
  intro x hx
  have eq : (P v).U.ι ((a v).f x) = (P v).U.ι 1 := by
    apply (P v).U.closure.center
    intro y
    rw [← (a v).represents,(h x hx y).eq,mul_inv_cancel_right,map_one,map_one,
      inv_one,one_mul,mul_one]
  rw [MonoidHom.mem_ker,MonoidHom.comp_apply,(P v).U.closure.includeH eq,map_one]

def TameOrders (M : ModelAt b w R v) (p : ℕ) :=
  ∀ i, p.Coprime (orderOf (M.h.u i))

theorem tame_at (M : ModelAt b w R v) (p : ℕ) (hp : p.Prime) (he : p ≠ v.val.p)
    (ho : p ≠ 2) : TameOrders M p := by
  have hc : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr
    (fun h => ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  have hd : p.Coprime v.val.p := hp.coprime_iff_not_dvd.mpr
    (fun h => he ((Nat.prime_dvd_prime_iff_eq hp v.val.prime).mp h))
  exact fun i => (hc.mul_right hd).of_dvd_right (M.h.divides i)

/-- On U over K all horizontal points are unramified. At a place away
from S and the coefficient the remaining test is the generic vertical
inertia. The quotient by that inertia is the one given by purity. -/
structure Trait (a : Actions P) (I : ℕ → Subgroup GQ) (v : Above L) (p : ℕ) where
  J : Subgroup (P v).U.PiG
  comparison : ∀ x ∈ J, ∀ y, Commute ((P v).U.lin x) ((P v).U.j y)
  unramified : ∀ x, Valid x → (∀ i, ¬p ∣ size x i) →
    ∀ σ ∈ I p, (P v).point x σ ∈ Subgroup.normalClosure (J : Set (P v).U.PiG)
  abhyankar : vertical a v J → TameOrders (P v) p → ∀ x, Valid x →
    ∀ i, p ∣ size x i → Nonempty (RootCover (I p) ((specialize a).residual x v)
      ((P v).h.u i) ((size x i).factorization p))

theorem Trait.contact {p : ℕ} (U : Trait a I v p) (ht : TameOrders (P v) p)
    (x : ℚ) (hx : Valid x) :
    ((∀ i, ¬p ∣ size x i) → (I p).map ((specialize a).residual x v) = ⊥) ∧
    ∀ i, p ∣ size x i → Transport ((I p).map ((specialize a).residual x v))
      ((P v).h.u i) ((size x i).factorization p) := by
  have hk := kill_vertical a v U.J U.comparison
  refine ⟨?_,fun i hi => (U.abhyankar hk ht x hx i hi).some.transport⟩
  intro hn
  apply eq_bot_iff.mpr
  rintro _ ⟨σ,hσ,rfl⟩
  have hm : Subgroup.normalClosure (U.J : Set (P v).U.PiG) ≤ ((P v).r.comp (a v).f).ker :=
    Subgroup.normalClosure_le_normal hk
  exact hm (U.unramified x hx hn σ hσ)

structure ModelsOverU (a : Actions P) (I : ℕ → Subgroup GQ) (G : ℕ → Prop)
    (Fr : ℚ → ℕ → GQ → Prop) (S B : ℕ) where
  two : 2 ∣ S
  avoids : ∀ q, G q → ¬q ∣ S
  trait : ∀ v : Above L, ∀ p, p.Prime → p ≠ v.val.p → ¬p ∣ S → Trait a I v p
  /-- The smooth proper compactification at a split prime. At the
  three disjoint sections use the tame root parameters. H⁰ base change
  preserves transitivity. Point coordinates refer to the twist by g. -/
  twists : ∀ (v : Above L) (q : ℕ) (hp : q.Prime) (hg : G q) (he : q ≠ v.val.p),
    vertical a v (trait v q hp he (avoids q hg)).J → TameOrders (P v) q →
    (∀ y z, ∃ n, baseChange a v n * y = z) →
    ∀ g, Nonempty ((specialize a).Twist Fr B v g q)

namespace ModelsOverU
variable (c : ModelsOverU a I G Fr S B)
include c

theorem contact (v : Above L) (x : ℚ) (hx : Valid x) :
    Contact I (P v).h.loops S x ((specialize a).residual x v) := by
  intro p hp he hn
  exact (c.trait v p hp he hn).contact
    (tame_at _ p hp he (fun h => hn (h ▸ c.two))) x hx

theorem twist (hs : Spanning b L) (v : Above L) (g : (specialize a).F v)
    (q : ℕ) (hp : q.Prime) (hg : G q) (he : v.val.p < q) :
    Nonempty ((specialize a).Twist Fr B v g q) :=
  c.twists v q hp hg he.ne' (kill_vertical a v _ (c.trait v q hp he.ne' (c.avoids q hg)).comparison)
    (tame_at _ q hp he.ne' (fun h => c.avoids q hg (h ▸ c.two))) (transitive a v hs) g

end ModelsOverU
end Adelic
