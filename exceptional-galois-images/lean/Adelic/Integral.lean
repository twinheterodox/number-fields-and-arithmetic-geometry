module

public import Adelic.Extension

@[expose] public section
noncomputable section
namespace Adelic

instance (k : Kind) : Nonempty (Slots k) := by cases k <;> exact ⟨⟨0,by decide⟩⟩

variable {L R : ℕ} {w : Weights} {v : Above L} {F H : Type}
  [Group F] [IsSimpleGroup F] [Group H] [TopologicalSpace H] [CompactSpace H]
  {Z : RootData w v F} {r : H →* F} {B : Betti (Slots v.val.kind)}
  {Y : GroupInput Z R}

attribute [instance] GroupInput.group GroupInput.add GroupInput.moduleV

/-- Local data before constructing the arithmetic homomorphism. The group
PiG is the arithmetic fundamental group and N its geometric subgroup.
A denotes the faithful matrix group and G the field points of the model. -/
structure Realization (B : Betti (Slots v.val.kind)) (Y : GroupInput Z R) (r : H →* F) where
  PiG : Type
  [pg : Group PiG]
  [pt : TopologicalSpace PiG]
  N : Subgroup PiG
  [normal : N.Normal]
  A : Type
  [ag : Group A]
  [atop : TopologicalSpace A]
  [top : IsTopologicalGroup A]
  [t2 : T2Space A]
  G : Type
  [gg : Group G]
  ι : H →* G
  j : G →* A
  lin : PiG →* A
  geom : N →* H
  closed : IsClosed (geom.range : Set H)
  cont : Continuous lin
  embed : Continuous (j.comp ι)
  closure : ClosureData lin geom ι j
  comparison : Comparison B Y.data (geom.range.map r)
  layers : Layers r v.val.p (LieSpace v.val.p (Slots v.val.kind))
  operators : RootOperators layers
  root : RootLift layers
  matrix : Model layers ι

namespace Realization
attribute [instance] pg pt normal ag atop top t2 gg
variable (U : Realization B Y r)

omit [IsSimpleGroup F] [CompactSpace H] in
include U in
theorem test : LayerTest r v.val.p := U.root.test U.operators

omit [CompactSpace H] in
theorem geometrically_full (h : spreads B.orbit v.val.p) :
    Function.Surjective U.geom :=
  MonoidHom.range_eq_top.mp (U.comparison.integral U.closed Y.nori h U.test)

def Represents (f : U.PiG →* H) : Prop :=
  ∀ x y, U.lin x * U.j y * (U.lin x)⁻¹ =
    U.j (U.ι (f x)) * U.j y * (U.j (U.ι (f x)))⁻¹

theorem arithmetic (h : spreads B.orbit v.val.p) :
    ∃! f : U.PiG →* H, U.Represents f ∧ Continuous f ∧ ∀ n : U.N, f n = U.geom n := by
  have hs : Function.Surjective r := by
    have he := U.comparison.full Y.nori h
    rw [MonoidHom.range_eq_top.mpr (U.geometrically_full h),Subgroup.map_top] at he
    exact MonoidHom.range_eq_top.mp he
  obtain ⟨f,hf,he⟩ := U.closure.extend (U.geometrically_full h)
    (fun g hn => U.matrix.preserves g hn hs U.operators.irreducible)
  exact ⟨f,⟨he,U.closure.continuous U.embed U.cont he,hf⟩,
    fun _ hx => U.closure.unique hx.1 he⟩

end Realization
end Adelic
