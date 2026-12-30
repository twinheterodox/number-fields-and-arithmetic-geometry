module

public import Adelic.Avoid
public import Adelic.Twists

@[expose] public section
noncomputable section
namespace Adelic
open Finset
open scoped NumberField

def listValues {I k : Type} [Fintype I] (f : I → k) := univ.val.map f

theorem relabel {I k : Type} [Fintype I] (f g : I → k)
    (h : listValues f = listValues g) : ∃ e : Equiv.Perm I, ∀ i, g (e i) = f i := by
  classical
  have he : ∀ y, Nonempty ({i // f i = y} ≃ {i // g i = y}) := by
    intro y
    apply Fintype.card_eq.mp
    have hc := congrArg (Multiset.count y) h
    rw [listValues,listValues,Multiset.count_map,Multiset.count_map] at hc
    rw [Fintype.card_subtype,Fintype.card_subtype]
    simp only [eq_comm (a := y)] at hc
    exact hc
  exact ⟨Equiv.ofFiberEquiv (fun y => (he y).some),
    Equiv.ofFiberEquiv_map (fun y => (he y).some)⟩

def extendEval {Ω k K : Type} [AddCommGroup Ω] [Field k] [Field K] (j : k →+* K)
    (t : Eval Ω k) : Eval Ω K := (Units.map j.toMonoidHom).comp t

theorem Tests.extend {Ω I k K : Type} [AddCommGroup Ω] [Field k] [Field K] {w : I → Ω}
    {B : ℕ} {t : Eval Ω k} (h : Tests w t B) (j : k →+* K) : Tests w (extendEval j t) B := by
  constructor
  · exact fun i a he => h.1 i a (j.injective he)
  · intro s hs
    apply h.2
    apply j.injective
    rw [map_one,map_pow]
    exact hs

abbrev Slots (k : Kind) := Fin k.dim
abbrev Lattice (k : Kind) := Fin k.rank → ℤ
abbrev Weights := ∀ k : Kind, Slots k → Lattice k
abbrev Residue {L : ℕ} (v : Above L) := AlgebraicClosure (ZMod v.val.p)

theorem slot_bound (k : Kind) : Fintype.card (Slots k) ≤ 248 := by
  rw [Fintype.card_fin]
  cases k <;> decide

def Lattice.height {k : Kind} : Lattice k →+ ℤ := ∑ i, Pi.evalAddMonoidHom (fun _ => ℤ) i

/-- Spectral statements from the root decomposition. The subgroups P are
intersections with proper geometric parabolics. Only the determinant
character of the radical is needed in the line condition. -/
structure RootData (w : Weights) {L : ℕ} (v : Above L) (F : Type) [Group F] where
  eig : F → Multiset (Residue v)
  conj : ∀ g a, eig (a⁻¹*g*a) = eig g
  torus : ∀ t : Eval (Lattice v.val.kind) (ZMod v.val.p), ∃ g : F,
    eig g = listValues (fun i =>
      wt (extendEval (algebraMap (ZMod v.val.p) (Residue v)) t) (w v.val.kind i))
  jordan : ∀ g : F, ∃ t : Eval (Lattice v.val.kind) (Residue v),
    eig g = listValues (fun i => wt t (w v.val.kind i))
  parabolic : Subgroup F → Prop
  line : ∀ Γ : Subgroup F, (Γ →* (Residue v)ˣ) → Prop
  radical : ∀ P, parabolic P → ∀ Γ ≤ P, ∃ f, line Γ f ∧
    ∀ g : Γ, ∃ (t : Eval (Lattice v.val.kind) (Residue v)) (s : Finset (Slots v.val.kind)),
      eig g = listValues (fun i => wt t (w v.val.kind i)) ∧
      (f g : Residue v) = wt t (∑ i ∈ s, w v.val.kind i) ∧ s.Nonempty ∧
      ∀ i ∈ s, 0 < Lattice.height (w v.val.kind i)

variable {w : Weights} {L : ℕ} {v : Above L} {F : Type} [Group F]

def RootData.Separating (Z : RootData w v F) (g : F) :=
  ∃ t : Eval (Lattice v.val.kind) (Residue v), Separates (w v.val.kind) t ∧
    Z.eig g = listValues (fun i => wt t (w v.val.kind i))

def RootData.Free (Z : RootData w v F) (Γ : Subgroup F) : Prop :=
  ∀ P, Z.parabolic P → ¬Γ ≤ P

namespace Tower
variable {T : Tower L} (Z : ∀ v, RootData w v (T.F v))

def atPrime (L p : ℕ) (hp : p.Prime) (hl : L < p) (k : Kind) : Above L := ⟨⟨k,p,hp⟩,hl⟩

def Aux (B : ℕ) (a : T.Fixed) : Prop :=
  ∀ k, ∃ t : Eval (Lattice k) (Residue (a.v k)), Adelic.Tests (w k) t B ∧
    (Z (a.v k)).eig (a.elt k) = listValues (fun i => wt t (w k i))

theorem choose_aux {B : ℕ} (hB : 0 < B) : ∃ a : T.Fixed, Aux Z B a := by
  classical
  choose P hP using fun k => avoid_weights (w k) hB
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (L + univ.sup P + 1)
  let v := atPrime L p hpr (by omega)
  have : Fact p.Prime := ⟨hpr⟩
  choose t ht using fun k => hP k p (by have := le_sup (f := P) (mem_univ k); omega)
  choose g hg using fun k => (Z (v k)).torus (t k)
  refine ⟨⟨v,fun _ => rfl,g⟩,fun k => ?_⟩
  let j := algebraMap (ZMod (v k).val.p) (Residue (v k))
  exact ⟨extendEval j (t k),(ht k).extend j,hg k⟩

end Tower
end Adelic
