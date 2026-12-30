module

public import Adelic.Horizontal
public import Adelic.Open

@[expose] public section
noncomputable section
namespace Adelic

abbrev Marking := ∀ k, Betti (Slots k)

/-- The group schemes enter through their two groups of points, reduction,
Lie algebra, congruence layers and root data. Only the geometric action
and the linear arithmetic action are given at the outset. -/
structure ModelAt (b : Marking) (w : Weights) (R : ℕ) {L : ℕ} (v : Above L) where
  H : Type
  F : Type
  [integral : Group H]
  [residual : Group F]
  [topology : TopologicalSpace H]
  [hausdorff : T2Space H]
  [compact : CompactSpace H]
  [finite : Finite F]
  [simple : IsSimpleGroup F]
  nonabelian : ¬ IsMulCommutative F
  order : Nat.card F = splitOrder v.val.kind v.val.p
  r : H →* F
  closed : IsClosed (r.ker : Set H)
  roots : RootData w v F
  chevalley : GroupInput roots R
  h : Horizontal chevalley
  U : Realization (b v.val.kind) chevalley r
  point : ℚ → GQ →* U.PiG
  cont : ∀ x, Valid x → Continuous (point x)

attribute [instance] ModelAt.integral ModelAt.residual ModelAt.topology ModelAt.hausdorff
  ModelAt.compact ModelAt.finite ModelAt.simple

variable {b : Marking} {w : Weights} {R L : ℕ} {v : Above L}

structure Action (M : ModelAt b w R v) where
  f : M.U.PiG →* M.H
  represents : M.U.Represents f
  cont : Continuous f
  geometric : ∀ n : M.U.N, f n = M.U.geom n

abbrev Models (b : Marking) (w : Weights) (R L : ℕ) :=
  ∀ v : Above L, ModelAt b w R v

abbrev Actions (P : Models b w R L) := ∀ v, Action (P v)

def Spanning (b : Marking) (L : ℕ) :=
  ∀ v : Above L, spreads (b v.val.kind).orbit v.val.p

variable {P : Models b w R L}

theorem actions_exist (P : Models b w R L) (hs : Spanning b L) : Nonempty (Actions P) := by
  choose f hf using fun v => ((P v).U.arithmetic (hs v)).exists
  exact ⟨fun v => ⟨f v,(hf v).1,(hf v).2.1,(hf v).2.2⟩⟩

theorem action_unique (M : ModelAt b w R v) (a a' : Action M) : a.f = a'.f :=
  M.U.closure.unique a.represents a'.represents

def specialize (a : Actions P) : Tower L where
  H v := (P v).H
  F v := (P v).F
  nonabelian v := (P v).nonabelian
  orders v := (P v).order
  reduce v := (P v).r
  closed v := (P v).closed
  rho x v := (a v).f.comp ((P v).point x)
  continuous x hx v := (a v).cont.comp ((P v).cont x hx)

def rootTables (a : Actions P) : ∀ v, RootData w v ((specialize a).F v) :=
  fun v => (P v).roots

def baseChange (a : Actions P) (v : Above L) : (P v).U.N →* (P v).F :=
  ((P v).r.comp (a v).f).comp (P v).U.N.subtype

theorem transitive (a : Actions P) (v : Above L) (hs : Spanning b L) :
    ∀ y z, ∃ n : (P v).U.N, baseChange a v n * y = z := by
  intro y z
  have he := (P v).U.comparison.full (P v).chevalley.nori (hs v)
  have hm : z*y⁻¹ ∈ (P v).U.geom.range.map (P v).r := he.symm ▸ Subgroup.mem_top _
  obtain ⟨_,⟨n,rfl⟩,hn⟩ := Subgroup.mem_map.mp hm
  refine ⟨n,?_⟩
  change (P v).r ((a v).f n) * y = z
  rw [(a v).geometric,hn,inv_mul_cancel_right]

end Adelic
