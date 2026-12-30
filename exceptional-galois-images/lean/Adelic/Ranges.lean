module

public import Adelic.Classes
public import Adelic.Regular

@[expose] public section
noncomputable section
namespace Adelic.Tower
open Finset Filter Sieve

variable {L : ℕ} (T : Tower L)

def Found (Fr : ℚ → ℕ → GQ → Prop) (v : Above L) (g : T.F v) (q : ℕ) (x : ℚ) : Prop :=
  ∃ σ, Fr x q σ ∧ ∃ a : T.F v, a⁻¹*g*a = T.residual x v σ

def Supply (G : ℕ → Prop) (Fr : ℚ → ℕ → GQ → Prop) (C : ℕ) : Prop :=
  ∀ (v : Above L) (g : T.F v) (q : ℕ), q.Prime → G q → v.val.p < q →
    C*(T.sizeF v)^2 < q → ∃ R : Finset (ZMod q), q ≤ (C*T.sizeF v)*R.card ∧
      ∀ x, Valid x → Hit R x → T.Found Fr v g q x

variable {G : ℕ → Prop} {Fr : ℚ → ℕ → GQ → Prop} {C S A R : ℕ}

theorem classes_of_supply (hs : T.Supply G Fr C) : T.Classes G C := by
  intro v g q hp hq hl hu
  obtain ⟨U,hm,h⟩ := hs v g q hp hq hl hu
  refine ⟨U,hm,?_⟩
  intro x hx hh
  obtain ⟨σ,_,a,ha⟩ := h x hx hh
  exact ⟨a,σ,ha.symm⟩

structure Fixed where
  v : Kind → Above L
  kind : ∀ k, (v k).val.kind = k
  elt : ∀ k, T.F (v k)

variable {T} (w : T.Fixed)
namespace Fixed

def bound := ∑ k, ((w.v k).val.p + T.sizeF (w.v k))

theorem le (k : Kind) : (w.v k).val.p ≤ w.bound ∧ T.sizeF (w.v k) ≤ w.bound := by
  have h : (w.v k).val.p + T.sizeF (w.v k) ≤ w.bound :=
    single_le_sum (f := fun k => (w.v k).val.p + T.sizeF (w.v k))
      (fun _ _ => Nat.zero_le _) (mem_univ k)
  omega

def topPrime (C N : ℕ) :=
  2*width (C*w.bound) (Fintype.card Kind) (w.bound+C*w.bound^2+1) N

def has (G : ℕ → Prop) (Fr : ℚ → ℕ → GQ → Prop) (C N : ℕ) (k : Kind) (x : ℚ) :=
  ∃ q : ℕ, q.Prime ∧ G q ∧ q ≤ w.topPrime C N ∧ T.Found Fr (w.v k) (w.elt k) q x

theorem witness (hg : Many G) (hs : T.Supply G Fr C) :
    Negligible (fun N x => ∃ k, ¬w.has G Fr C N k x) := by
  refine sieve hg (Slow.const (C*w.bound)) (Slow.const (Fintype.card Kind))
    (Slow.const (w.bound+C*w.bound^2+1)) (w.has G Fr C) (fun _ => le_rfl) ?_
  intro N k q hp hq hl hu
  obtain ⟨h₁,h₂⟩ := w.le k
  have h₃ := Nat.mul_le_mul_left C (Nat.pow_le_pow_left h₂ 2)
  obtain ⟨U,hm,h⟩ := hs (w.v k) (w.elt k) q hp hq (by omega) (by omega)
  exact ⟨U,hm.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C h₂)),
    fun x hx hh => ⟨q,hp,hq,hu,h x hx hh⟩⟩

def splitAt (C A N : ℕ) := (w.topPrime C N)^A + bits (2*N)

theorem slow (C A : ℕ) : Slow (w.splitAt C A) := by
  have hh : Slow (fun N => bits (2*N)) := by
    apply ((Slow.const 2).mul Slow.length).mono
    filter_upwards [eventually_ge_atTop 2] with N hN
    exact (bits_mono (by rw [sq]; exact Nat.mul_le_mul_right N hN : 2*N ≤ N^2)).trans (bits_sq _)
  exact (((Slow.const 2).mul (slow_width (Slow.const (C*w.bound))
    (Slow.const (Fintype.card Kind)) (Slow.const (w.bound+C*w.bound^2+1)))).pow A).add hh

end Fixed

variable (t : ∀ v : Above L, Loops (T.F v) v.val R)

/-- The propagation step is separate from the sieve. A witness prime may
depend on the parameter and type, but works at every larger place of that type. -/
def Propagates (G : ℕ → Prop) (Fr : ℚ → ℕ → GQ → Prop) (A : ℕ) : Prop :=
  ∀ (x : ℚ), Valid x → ∀ (v : Above L) (q : ℕ), q.Prime → G q → q^A < v.val.p →
    T.Found Fr (w.v v.val.kind) (w.elt v.val.kind) q x →
    (∃ e : T.F v ≃* T.F v, e ((t v).u .one) ∈ (T.residual x v).range) →
      Function.Surjective (T.residual x v)

theorem counts {I : ℕ → Subgroup GQ} (hS : 0 < S)
    (hc : ∀ v, ∀ x, Valid x → Contact I (t v) S x (T.residual x v))
    (hg : Many G) (hs : T.Supply G Fr C) (hp : Propagates w t G Fr A) : T.Counts := by
  have h := ((T.lower_range hg (T.classes_of_supply hs) (w.slow C A)).or
    (w.witness hg hs)).or (scarce S)
  have he : Negligible (fun _ x => x ∉ T.qualified) := by
    apply h.sub
    filter_upwards with N x hx hn he
    by_contra! hd
    apply he
    intro v
    by_cases hl : v.val.p ≤ w.splitAt C A N
    · exact hd.1.1 v hl
    obtain ⟨q,hq,hg',hu,hf⟩ := hd.1.2 v.val.kind
    have hl' := lt_of_not_ge hl
    unfold Fixed.splitAt at hl'
    have hpow := Nat.pow_le_pow_left hu A
    exact hp x hx v q hq hg' (by omega) hf
      (regular hS (hc v x hx) hx hn hd.2 (by omega))
  exact ⟨he.ints,he.rats⟩

theorem combine {I : ℕ → Subgroup GQ} (hS : 0 < S) (hL : 2 ≤ L) (hr : R^2 ≤ L)
    (hc : ∀ v, ∀ x, Valid x → Contact I (t v) S x (T.residual x v))
    (hl : T.Congruences) (hg : Many G) (hs : T.Supply G Fr C)
    (hp : Propagates w t G Fr A) : T.Conclusion :=
  assemble ⟨hS,hL,R,I,hr,fun v => ⟨t v,hc v⟩⟩ hl (counts w t hS hc hg hs hp)

end Adelic.Tower
