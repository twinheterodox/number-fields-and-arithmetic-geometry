module

public import Adelic.Inertia
public import Adelic.Counting
public import Adelic.Filtration
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.AbsoluteGaloisGroup

@[expose] public section
noncomputable section
namespace Adelic

abbrev GQ := AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ

abbrev Above (L : ℕ) := {v : Place // L < v.p}

instance {L : ℕ} (v : Above L) : Fact v.val.p.Prime := ⟨v.val.prime⟩

/-- The integral representations and fixed reductions, indexed by both
types and every prime above L. Only values at valid parameters are used. -/
structure Tower (L : ℕ) where
  H : Above L → Type
  F : Above L → Type
  [igroup : ∀ v, Group (H v)]
  [rgroup : ∀ v, Group (F v)]
  [topology : ∀ v, TopologicalSpace (H v)]
  [hausdorff : ∀ v, T2Space (H v)]
  [finite : ∀ v, Finite (F v)]
  [simple : ∀ v, IsSimpleGroup (F v)]
  nonabelian : ∀ v, ¬ IsMulCommutative (F v)
  orders : ∀ v, Nat.card (F v) = splitOrder v.val.kind v.val.p
  reduce : ∀ v, H v →* F v
  closed : ∀ v, IsClosed ((reduce v).ker : Set (H v))
  rho : ℚ → ∀ v, GQ →* H v
  continuous : ∀ x, Valid x → ∀ v, Continuous (rho x v)

attribute [instance] Tower.igroup Tower.rgroup Tower.topology Tower.hausdorff Tower.finite Tower.simple

variable {L : ℕ}

def LayerTest {H F : Type} [Group H] [Group F] [TopologicalSpace H]
    (r : H →* F) (p : ℕ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod p) V) (T : Layers r p V),
    T.Irreducible ∧ ∃ x : H, x^p ∈ T.K 0 ∧ T.jet 0 (x^p) ≠ 0 ∧
      ∃ d : ℕ, d < p ∧ (T.act (r x) - 1)^d = 0

theorem LayerTest.lifts {H F : Type} [Group H] [Group F] [TopologicalSpace H]
    {r : H →* F} {p : ℕ} [Fact p.Prime] (h : LayerTest r p) : Lifts r := by
  obtain ⟨V,_,_,T,hi,x,hx,hn,d,hd,hu⟩ := h
  exact T.lifts hi x hx hn hd hu

namespace Tower
variable (T : Tower L)

def residual (x : ℚ) (v : Above L) := (T.reduce v).comp (T.rho x v)

def qualified : Set ℚ := {x | ∀ v, Function.Surjective (T.residual x v)}

def Counts : Prop := Rare 1 (intMiss T.qualified) ∧ Rare 2 (ratMiss T.qualified)

def Geometric (S : ℕ) : Prop :=
  0 < S ∧ 2 ≤ L ∧ ∃ (C : ℕ) (I : ℕ → Subgroup GQ), C^2 ≤ L ∧
    ∀ v : Above L, ∃ t : Loops (T.F v) v.val C, ∀ x, Valid x →
      Contact I t S x (T.residual x v)

def Congruences : Prop := ∀ v, LayerTest (T.reduce v) v.val.p

def Joint {ι : Type} (point : ι → ℚ) : Prop :=
  Function.Surjective (fun g : GQ => fun i : ι => fun v : Above L => T.rho (point i) v g)

def Conclusion : Prop :=
  ∃ (X : Set ℕ) (Y : Set ℚ), (∀ n ∈ X, 1 < n) ∧ (∀ y ∈ Y, y ≠ 0 ∧ y ≠ 1) ∧
    (∀ z : ℤ, (z : ℚ) ∈ Y ↔ ∃ n ∈ X, z = (n : ℤ)) ∧
    Estimate 1 (natMiss X) ∧ Estimate 2 (ratMiss Y) ∧
    T.Joint (fun n : X => (n.val : ℚ)) ∧ T.Joint (fun x : Y => x.val)

variable {T} {S : ℕ}

theorem distinct_parameters (hg : T.Geometric S) {x y : ℚ}
    (hx : x ∈ Extension S T.qualified) (hy : y ∈ Extension S T.qualified)
    (v : Above L) (he : (T.residual x v).ker = (T.residual y v).ker) : x = y := by
  obtain ⟨hS,hL,C,I,hC,ht⟩ := hg
  obtain ⟨t,h⟩ := ht v
  have hx' := hx.2.1.1
  have hy' := hy.2.1.1
  apply extension_separation hS v.val.prime hx hy
  exact Contact.matching (hx.1 v) (hy.1 v) he (h x hx') (h y hy') hx' hy'
    (hL.trans_lt v.property) (hC.trans_lt v.property)

theorem joint_of_embedding (hg : T.Geometric S) (hc : T.Congruences)
    {ι : Type} {point : ι → ℚ} (hi : Function.Injective point)
    (hm : ∀ i, point i ∈ Extension S T.qualified) : T.Joint point := by
  intro t
  let f (a : ι × Above L) := T.rho (point a.1) a.2
  let r (a : ι × Above L) := T.reduce a.2
  have hd (a b : ι × Above L) (hne : a ≠ b) :
      ((r a).comp (f a)).ker ≠ ((r b).comp (f b)).ker := by
    rcases a with ⟨i,v⟩
    rcases b with ⟨j,w⟩
    intro h
    change (T.residual (point i) v).ker = (T.residual (point j) w).ker at h
    have he : v.val = w.val := place_of_kernel _ _
      ((hm i).1 v) ((hm j).1 w) (T.orders v) (T.orders w) h
    have : v = w := Subtype.ext he
    subst w
    have hij := hi (distinct_parameters hg (hm i) (hm j) v h)
    exact hne (Prod.ext hij rfl)
  obtain ⟨g,hg'⟩ := simultaneous (G := fun a : ι × Above L => T.H a.2)
    (F := fun a => T.F a.2) f r (fun a => T.continuous _ (hm a.1).2.1.1 _)
    (fun a => T.closed a.2) (fun a => (hc a.2).lifts) (fun a => T.nonabelian a.2)
    (fun a => (hm a.1).1 a.2) hd (fun a => t a.1 a.2)
  exact ⟨g,funext fun i => funext fun v => hg' (i,v)⟩

/-- Intermediate reduction. The geometry, layer data and quantitative
residual estimates are separate obligations for the exceptional systems. -/
theorem assemble (hg : T.Geometric S) (hc : T.Congruences) (hq : T.Counts) :
    T.Conclusion := by
  let Y := Extension S T.qualified
  let X := integerPart Y
  refine ⟨X,Y,fun _ hn => hn.1,fun y hy => (valid_iff y).mp hy.2.1.1,?_,
    (integer_count S hq.1).estimate,(rational_count hg.1 hq.2).estimate,?_,?_⟩
  · intro z
    constructor
    · intro hz
      obtain ⟨n,he,hn,h₁,h₂⟩ := (extension_integers S T.qualified z).mp hz
      exact ⟨n,⟨hn,h₁,h₂,Or.inl ⟨n,hn,rfl⟩⟩,he⟩
    · rintro ⟨n,hn,rfl⟩
      rw [Int.cast_natCast]
      exact hn.2
  · apply joint_of_embedding hg hc _ (fun i => i.property.2)
    intro i j h
    exact Subtype.ext (Nat.cast_injective (R := ℚ) h)
  · exact joint_of_embedding hg hc Subtype.val_injective (fun i => i.property)

end Tower
end Adelic
