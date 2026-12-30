module

public import Adelic.Graded

@[expose] public section
noncomputable section
namespace Adelic

/-- The odd block after coefficient extension, with the action on
the whole cohomology before projecting. -/
structure Packet (k : Kind) where
  A : Type
  [group : Group A]
  [finite : Fintype A]
  K : Type
  [field : Field K]
  [char : CharZero K]
  W : Type
  [add : AddCommGroup W]
  [moduleW : Module K W]
  V : Type
  [addV : AddCommGroup V]
  [moduleV : Module K V]
  [nonzero : Nontrivial V]
  D : Frame K A W
  block : D.OddBlock (Fin k.degree) V

namespace Packet
attribute [instance] group finite field char add moduleW addV moduleV nonzero
variable {k : Kind} (U : Packet k)

def Projects : Prop :=
  (∀ x, U.D.P (U.D.P x) = U.D.P x) ∧
  Function.Injective U.block.scalar ∧ LinearMap.range U.D.P = LinearMap.range U.block.scalar ∧
  ∀ (g : Module.End U.K U.W) (e : Equiv.Perm U.A),
    (∀ a x, g (U.D.diag a x) = U.D.diag (e a) (g x)) →
    (∀ x, g (U.D.z x) = U.D.z (g x)) → ∀ x, g (U.D.P x) = U.D.P (g x)

theorem projects : U.Projects :=
  ⟨U.D.idempotent,U.block.faithful,U.block.one_copy,U.D.invariant⟩

end Packet

variable {b : Marking} {w : Weights} {R L D : ℕ} {P : Models b w R L} {a : Actions P}
  {I : ℕ → Subgroup GQ} {G : ℕ → Prop} {Fr : ℚ → ℕ → GQ → Prop}
  {V : Set ℚ} {K : Type} [Group K] [Finite K] {res : GQ →* K}

open Signed
open scoped NumberField

def ClosedPoint.reduction {k : Kind} {q : ℕ} {c : ℕ → ℚ} (Q : ClosedPoint k q c)
    {E : Type} [Field E] (s : Multiset E) : Prop :=
  ∃ (r : 𝓞 Qbar →+* E) (z : Slots k → E), s = listValues z ∧
    ∀ i (y : 𝓞 Qbar), (y:Qbar) = (q:Qbar)^58 * (Q.adj i)⁻¹ → z i = r y / (q:E)^58

/-- Specialization of the lisse sheaves, traces of the frame family
minus its quotient, and reduction of the characteristic polynomial. -/
def AtSplit (a : Actions P) (G : ℕ → Prop) (Fr : ℚ → ℕ → GQ → Prop) :=
  ∀ x, Valid x → ∀ q, q.Prime → G q → ∀ σ, Fr x q σ → ∀ k,
    ∃ c : ℕ → ℚ, ∀ v : Above L, v.val.kind = k → q ≠ v.val.p →
      ∃ Q : ClosedPoint k q c, Q.reduction
        ((rootTables a v).eig ((specialize a).residual x v σ))

theorem points (h : AtSplit a G Fr) : Tower.PointData (rootTables a) G Fr := by
  intro x hx q hp hg σ hσ k
  obtain ⟨c,hc⟩ := h x hx q hp hg σ hσ k
  refine ⟨k.half,2^k.rank,c,k.small,by positivity,?_⟩
  intro v hv he
  obtain ⟨Q,hQ⟩ := hc v hv he
  exact ⟨Q.arithmetic,hQ⟩

/-- The cohomological comparison in large characteristic. The carrier
test uses one closed fibre per coefficient. No condition of good reduction
at the coefficient is imposed on the rational parameter. -/
structure ComparisonData (a : Actions P) (I : ℕ → Subgroup GQ) (G : ℕ → Prop)
    (Fr : ℚ → ℕ → GQ → Prop) (V : Set ℚ) (res : GQ →* K) (D : ℕ) where
  special : AtSplit a G Fr
  q : Above L → ℕ
  fibre : ∀ v, Fibre (q v) v.val.kind.half
  compactification : ∀ v, Compactification (fibre v)
  flags : (∀ v, Function.Injective (compactification v).inclusion) →
    Tower.OnOpen (rootTables a) I Fr V res D

theorem ComparisonData.powerAt (U : ComparisonData a I G Fr V res D)
    (hl : inertiaPower (Nat.card K) D*(2*halfWidth) < L) :
    Tower.PowerAt (rootTables a) Fr (inertiaPower (Nat.card K) D)
      (inertiaPower (Nat.card K) D * halfWidth) :=
  (U.flags (fun v => (U.fibre v).injects _ (U.compactification v).e
    (U.compactification v).boundary)).powerAt hl

end Adelic
