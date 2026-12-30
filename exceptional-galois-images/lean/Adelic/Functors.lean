module

public import Adelic.GoodPoint

@[expose] public section
noncomputable section
namespace Adelic
open Signed Finset

/-- Eigenvalues of a subquotient of the i-th exterior power of an
endomorphism representation. The two entries of each ratio come
from the same twisted middle cohomology. -/
def Factors (D n i : ℕ) (x : Qbar) : Prop :=
  ∃ (F : Flag D n) (a b : Fin i → Qbar), x = ∏ j, a j / b j ∧
    ∀ j, F.mult n n (a j) ≠ 0 ∧ F.mult n n (b j) ≠ 0

variable {D n i ℓ e : ℕ} {k : Type} [Field k]

theorem Factors.generated {x : Qbar} (h : Factors D n i x) : Generated D x := by
  classical
  obtain ⟨F,a,b,rfl,h⟩ := h
  suffices ∀ s : Finset (Fin i), Generated D (∏ j ∈ s, a j / b j) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact .unit
  | @insert j s hj ih =>
    rw [prod_insert hj,div_eq_mul_inv]
    exact .mul (.mul (.fibre F (by omega) (h j).1) (.inv (.fibre F (by omega) (h j).2))) ih

def Hodge (n i : ℕ) (a : ℤ) : Prop :=
  ∃ u v : Fin i → ℤ, a = ∑ j, (u j - v j) ∧
    ∀ j, 0 ≤ u j ∧ u j ≤ n ∧ 0 ≤ v j ∧ v j ≤ n

theorem Hodge.bound {a : ℤ} (h : Hodge n i a) : a.natAbs ≤ i*n := by
  obtain ⟨u,v,rfl,h⟩ := h
  have hb (j : Fin i) : (u j - v j).natAbs ≤ n := by have := h j; omega
  have ha := Int.natAbs_sum_le (s := univ) (f := fun j => u j - v j)
  exact ha.trans (by simpa using sum_le_sum (s := univ) fun j _ => hb j)

/-- Integral specialization of a characteristic root before reduction. -/
def OnLattice (D n i : ℕ) (y : kˣ) :=
  ∃ (O : Type) (_ : CommRing O) (ι : O →+* Qbar) (r : O →+* k) (x : O),
    Function.Injective ι ∧ Factors D n i (ι x) ∧ r x = (y : k)

theorem restrict_line {K : Type} [Group K] [Finite K] (res : GQ →* K)
    (J : Subgroup GQ) (f : GQ →* kˣ)
    (h : ∀ g ∈ J, res g = 1 → OnLattice D n i (f g)) :
    ∀ σ ∈ J, Reduced D (f σ ^ Nat.card K) := by
  intro σ hσ
  obtain ⟨O,inst,ι,r,x,hi,hx,hy⟩ := h (σ ^ Nat.card K) (J.pow_mem hσ _)
    (by rw [map_pow,pow_card_eq_one'])
  rw [map_pow] at hy
  exact ⟨O,inst,ι,r,x,hi,hx.generated,hy⟩

/-- Eigenvalues on the potentially semistable module, and the
finite-order diagonalization criterion in characteristic zero. -/
structure TypeData (J : Subgroup GQ) (D n i : ℕ) where
  V : Type
  [group : Group V]
  act : J →* V
  eigen : ∀ g : J, ∃ (r : ℕ) (a : Fin r → Qbar), (∀ j, Factors D n i (a j)) ∧
    ∀ b : ℕ, (∀ j, (a j)^b = 1) → act g ^ b = 1

variable {J : Subgroup GQ} {U : Tame J ℓ} {f χ : GQ →* kˣ}

def TypeData.finiteType (t : TypeData J D n i) : FiniteType J D where
  V := t.V
  group := t.group
  act := t.act
  diagonal g := by
    obtain ⟨r,a,h,hb⟩ := t.eigen g
    exact ⟨r,a,fun j => (h j).generated,hb⟩

attribute [instance] TypeData.group

structure Ramification (t : TypeData J D n i) (ℓ B : ℕ) where
  W : Subgroup J
  restricted : Subgroup J
  wild : ∀ w ∈ W, ∃ m : ℕ, t.act w ^ (ℓ^m) = 1
  tame : ∀ g ∈ restricted, ∃ w ∈ W, ∃ u : J, g = w * u^B

/-- The lattice comparison is applied to a simple factor over the
ramified trait. The uniformizer relation translates its value to the
original generator. -/
structure AtCoefficient (U : Tame J ℓ) (e D n i : ℕ) (f χ : GQ →* kˣ) where
  t : TypeData J D n i
  change : Ramification t ℓ (inertiaPower e D)
  weights : Set ℤ
  hodge : ∀ a ∈ weights, Hodge n i a
  semistable : Prop
  descent : change.restricted ≤ t.act.ker → semistable
  τ' : GQ
  uniformizer : ∀ ψ : GQ →* kˣ, IsOpen (ψ.ker : Set GQ) → ψ τ' = ψ U.τ ^ inertiaPower e D
  caruso : semistable → (∀ a ∈ weights, 0 ≤ a + (halfWidth:ℤ) ∧
    a + (halfWidth:ℤ) ≤ 2*(halfWidth:ℤ)) → 2*halfWidth ≤ ℓ-2 →
    inertiaPower e D*(2*halfWidth) < ℓ-1 →
    ∃ (h : ℕ) (z : kˣ) (d : ℕ → ℕ), 0 < h ∧ orderOf z = ℓ^h-1 ∧
      χ U.τ = z ^ stride ℓ h ∧ f τ' * χ τ' ^ halfWidth = z ^ readDigits ℓ h d ∧
      ∀ j < h, d j ≤ inertiaPower e D * (2*halfWidth)

def AtCoefficient.localData (a : AtCoefficient U e D n i f χ)
    (hi : i ≤ 248) (hn : n ≤ 58) (hf : IsOpen (f.ker : Set GQ))
    (hc : IsOpen (χ.ker : Set GQ)) : Local U e D f χ where
  M := a.t.finiteType
  R := ⟨a.change.W,a.change.restricted,a.change.wild,a.change.tame⟩
  i := i
  d := n
  exterior := hi
  dimension := hn
  weights := a.weights
  weight x hx := (a.hodge x hx).bound
  semistable := a.semistable
  descent := a.descent
  lattice hs hw hr hb := by
    obtain ⟨h,z,d,hh,hz,he,hd,hj⟩ := a.caruso hs hw hr hb
    rw [a.uniformizer f hf,a.uniformizer χ hc,← pow_mul,mul_comm (inertiaPower e D),
      pow_mul,← mul_pow] at hd
    exact ⟨h,z,d,hh,hz,he,hd,fun j h' => (hj j h').trans_eq (by ring)⟩

end Adelic
