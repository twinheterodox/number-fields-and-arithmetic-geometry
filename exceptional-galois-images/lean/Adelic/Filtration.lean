module

public import Adelic.Product
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.Group

@[expose] public section
noncomputable section
namespace Adelic

variable {p : ℕ} {V : Type} [AddCommGroup V] [Module (ZMod p) V]

open Polynomial in
theorem vanishing_sum [Fact p.Prime] (A : Module.End (ZMod p) V) {d : ℕ}
    (hd : d < p) (h : (A - 1)^d = 0) :
    ∑ i ∈ Finset.range p, A^i = 0 := by
  have he : (∑ i ∈ Finset.range p, (X : (ZMod p)[X])^i) = (X - 1)^(p-1) := by
    have hn : (X : (ZMod p)[X]) - 1 ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ZMod p)
    apply mul_right_cancel₀ hn
    rw [geom_sum_mul,← pow_succ,Nat.sub_add_cancel (by omega),sub_pow_char (p := p),one_pow]
  have he' := congrArg (aeval (R := ZMod p) A) he
  simp only [map_sum,map_pow,aeval_X,map_sub,map_one] at he'
  exact he'.trans (pow_eq_zero_of_le (by omega) h)

variable {H S : Type} [Group H] [Group S] [TopologicalSpace H] {r : H →* S}

/-- Congruence data indexed starting at the kernel of reduction modulo p.
Only the restriction of each jet to its own subgroup matters. -/
structure Layers (r : H →* S) (p : ℕ) (V : Type) [AddCommGroup V] [Module (ZMod p) V] where
  K : ℕ → Subgroup H
  first : K 0 = r.ker
  basis : ∀ x : H, ∀ o : Set H, IsOpen o → x ∈ o →
    ∃ n, ∀ y : H, x*y⁻¹ ∈ K n → y ∈ o
  jet : ℕ → H → V
  add : ∀ n, ∀ a ∈ K n, ∀ b ∈ K n, jet n (a*b) = jet n a + jet n b
  next : ∀ n, ∀ a ∈ K n, jet n a = 0 → a ∈ K (n+1)
  power : ∀ n, ∀ a ∈ K n, a^p ∈ K (n+1) ∧ jet (n+1) (a^p) = jet n a
  act : S → Module.End (ZMod p) V
  conj : ∀ g : H, ∀ a ∈ K 0, jet 0 (g*a*g⁻¹) = act (r g) (jet 0 a)

namespace Layers
variable (L : Layers r p V)

theorem zero (n : ℕ) : L.jet n 1 = 0 := by
  have h := L.add n 1 (L.K n).one_mem 1 (L.K n).one_mem
  rw [one_mul] at h
  exact (add_left_cancel ((add_zero _).trans h)).symm

theorem neg (n : ℕ) {a : H} (ha : a ∈ L.K n) : L.jet n a⁻¹ = - L.jet n a := by
  have h := L.add n a ha a⁻¹ ((L.K n).inv_mem ha)
  rw [mul_inv_cancel,L.zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem conjugate {a : H} (ha : a ∈ L.K 0) (x : H) : x*a*x⁻¹ ∈ L.K 0 := by
  rw [L.first] at ha ⊢
  exact Subgroup.Normal.conj_mem _ ha _

theorem conjugate_power {a : H} (ha : a ∈ L.K 0) (x : H) (n : ℕ) :
    L.jet 0 (x^n*a*(x^n)⁻¹) = (L.act (r x)^n) (L.jet 0 a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x^(n+1)*a*(x^(n+1))⁻¹ = x*(x^n*a*(x^n)⁻¹)*x⁻¹ by group,
      L.conj x _ (L.conjugate ha _),ih,pow_succ',mul_apply_eq_comp]

theorem power_error {g x : H} (h : r g = r x) (n : ℕ) :
    g^n*(x^n)⁻¹ ∈ L.K 0 ∧
    L.jet 0 (g^n*(x^n)⁻¹) = (∑ i ∈ Finset.range n, L.act (r x)^i) (L.jet 0 (g*x⁻¹)) := by
  have ha : g*x⁻¹ ∈ L.K 0 := by
    rw [L.first,MonoidHom.mem_ker,map_mul,map_inv,h,mul_inv_cancel]
  induction n with
  | zero => simp [L.zero]
  | succ n ih =>
    rw [show g^(n+1)*(x^(n+1))⁻¹ =
      g^n*(x^n)⁻¹*(x^n*(g*x⁻¹)*(x^n)⁻¹) by group]
    have hb := L.conjugate ha (x^n)
    refine ⟨(L.K 0).mul_mem ih.1 hb,?_⟩
    rw [L.add 0 _ ih.1 _ hb,ih.2,L.conjugate_power ha,Finset.sum_range_succ,
      LinearMap.add_apply]

/-- A root lift has the same first nonzero jet after taking the p-th
power as the standard root element, regardless of the choice of lift. -/
theorem root_power [Fact p.Prime] {g x : H} (h : r g = r x) (hx : x^p ∈ L.K 0)
    {d : ℕ} (hd : d < p) (hu : (L.act (r x) - 1)^d = 0) :
    g^p ∈ L.K 0 ∧ L.jet 0 (g^p) = L.jet 0 (x^p) := by
  obtain ⟨ha,he⟩ := L.power_error h p
  rw [vanishing_sum _ hd hu,LinearMap.zero_apply] at he
  have hm := (L.K 0).mul_mem ha hx
  have hv := L.add 0 _ ha _ hx
  rw [inv_mul_cancel_right] at hm hv
  exact ⟨hm,by rw [hv,he,zero_add]⟩

def part (D : Subgroup H) : AddSubgroup V where
  carrier := {v | ∃ a ∈ D, a ∈ L.K 0 ∧ L.jet 0 a = v}
  zero_mem' := ⟨1,D.one_mem,(L.K 0).one_mem,L.zero 0⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,ha',rfl⟩ ⟨b,hb,hb',rfl⟩
    exact ⟨a*b,D.mul_mem ha hb,(L.K 0).mul_mem ha' hb',L.add _ _ ha' _ hb'⟩
  neg_mem' := by
    rintro _ ⟨a,ha,ha',rfl⟩
    exact ⟨a⁻¹,D.inv_mem ha,(L.K 0).inv_mem ha',L.neg _ ha'⟩

theorem stable {D : Subgroup H} (hs : D.map r = ⊤) (s : S) (v : V)
    (hv : v ∈ L.part D) : L.act s v ∈ L.part D := by
  have hm : s ∈ D.map r := by rw [hs]; trivial
  obtain ⟨g,hg,rfl⟩ := Subgroup.mem_map.mp hm
  obtain ⟨a,ha,ha',rfl⟩ := hv
  exact ⟨g*a*g⁻¹,D.mul_mem (D.mul_mem hg ha) (D.inv_mem hg),L.conjugate ha' _,
    L.conj g a ha'⟩

theorem all_layers {D : Subgroup H} (h : ∀ v, v ∈ L.part D) (n : ℕ) (v : V) :
    ∃ a ∈ D, a ∈ L.K n ∧ L.jet n a = v := by
  induction n with
  | zero => exact h v
  | succ n ih =>
    obtain ⟨a,ha,ha',rfl⟩ := ih
    have he := L.power n a ha'
    exact ⟨a^p,D.pow_mem ha _,he.1,he.2⟩

theorem approximate {D : Subgroup H} (hs : D.map r = ⊤) (h : ∀ v, v ∈ L.part D)
    (x : H) (n : ℕ) : ∃ y ∈ D, x*y⁻¹ ∈ L.K n := by
  induction n with
  | zero =>
    have hm : r x ∈ D.map r := by rw [hs]; trivial
    obtain ⟨y,hy,he⟩ := Subgroup.mem_map.mp hm
    exact ⟨y,hy,by rw [L.first,MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]⟩
  | succ n ih =>
    obtain ⟨y,hy,hxy⟩ := ih
    obtain ⟨a,ha,ha',he⟩ := L.all_layers h n (L.jet n (x*y⁻¹))
    refine ⟨a*y,D.mul_mem ha hy,?_⟩
    rw [mul_inv_rev,← mul_assoc]
    have hi := (L.K n).inv_mem ha'
    apply L.next n _ ((L.K n).mul_mem hxy hi)
    rw [L.add n _ hxy _ hi,L.neg _ ha',he,add_neg_cancel]

/-- The only representation-theoretic test on the layer is irreducibility. -/
def Irreducible : Prop :=
  ∀ W : Submodule (ZMod p) V, (∀ s v, v ∈ W → L.act s v ∈ W) →
    W = ⊥ ∨ W = ⊤

theorem lifts [Fact p.Prime] (hi : L.Irreducible) (x : H) (hx : x^p ∈ L.K 0)
    (hn : L.jet 0 (x^p) ≠ 0) {d : ℕ} (hd : d < p)
    (hu : (L.act (r x) - 1)^d = 0) : Lifts r := by
  intro D hD hs
  have hm : r x ∈ D.map r := by rw [hs]; trivial
  obtain ⟨g,hg,he⟩ := Subgroup.mem_map.mp hm
  obtain ⟨hk,hv⟩ := L.root_power he hx hd hu
  let W := AddSubgroup.toZModSubmodule p (L.part D)
  have hw : W = ⊤ := by
    refine (hi W (L.stable hs)).resolve_left fun hb => hn ?_
    have hm' : L.jet 0 (x^p) ∈ W := ⟨g^p,D.pow_mem hg _,hk,hv⟩
    rw [hb] at hm'
    exact hm'
  have hp (v : V) : v ∈ L.part D := show v ∈ W by rw [hw]; trivial
  apply top_unique
  intro a _
  have hc : a ∈ closure (D : Set H) := by
    apply mem_closure_iff.mpr
    intro o ho ha
    obtain ⟨n,hb⟩ := L.basis a o ho ha
    obtain ⟨b,hb',hab⟩ := L.approximate hs hp a n
    exact ⟨b,hb b hab,hb'⟩
  rw [hD.closure_eq] at hc
  exact hc

end Layers
end Adelic
