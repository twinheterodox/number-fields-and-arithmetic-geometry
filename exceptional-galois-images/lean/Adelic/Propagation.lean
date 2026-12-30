module

public import Adelic.RootData

@[expose] public section
noncomputable section
namespace Adelic
open Finset Filter
open scoped NumberField

theorem SplitPrimes.above {G : ℕ → Prop} (h : SplitPrimes G) (m : ℕ) :
    SplitPrimes (fun q => G q ∧ m < q) := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,?_⟩
  filter_upwards [hc,eventually_gt_atTop m] with Y hy hm
  obtain ⟨P,hp,hP⟩ := hy
  refine ⟨P,hp,fun q hq => ?_⟩
  obtain ⟨ha,hb,hd,he⟩ := hP q hq
  exact ⟨ha,⟨hb,hm.trans_le hd⟩,hd,he⟩

theorem nonzero {p q : ℕ} (k : Type) [Field k] [CharP k p] (hp : p.Prime)
    (hq : q.Prime) (h : q ≠ p) : (q:k) ≠ 0 := by
  rw [Ne,CharP.cast_eq_zero_iff k p]
  exact fun he => h ((Nat.prime_dvd_prime_iff_eq hp hq).mp he).symm

namespace Tower
variable {w : Weights} {L d M B C R : ℕ} {T : Tower L}
  (Z : ∀ v, RootData w v (T.F v)) {G : ℕ → Prop} {Fr : ℚ → ℕ → GQ → Prop}

/-- Common normalized adjoint spectrum at good split residue points. -/
def Compatible (G : ℕ → Prop) (Fr : ℚ → ℕ → GQ → Prop) (d M : ℕ) : Prop :=
  ∀ x, Valid x → ∀ q, q.Prime → G q → ∀ σ, Fr x q σ → ∀ k,
    ∃ u : Spectrum (Slots k) q d M, ∀ v : Above L, v.val.kind = k → q ≠ v.val.p →
      ∃ r : 𝓞 u.E →+* Residue v, (Z v).eig (T.residual x v σ) = listValues (u.value r)

/-- Character assertion restricted to the line under consideration. -/
def PowerAt (Fr : ℚ → ℕ → GQ → Prop) (B C : ℕ) : Prop :=
  ∀ x, Valid x → ∀ v, ∀ f, (Z v).line (T.residual x v).range f →
    ∀ q, q.Prime → q ≠ v.val.p → ∀ σ, Fr x q σ →
    ∃ c : ℤ, c.natAbs ≤ C ∧ (f ((T.residual x v).rangeRestrict σ) : Residue v)^B =
      (q : Residue v)^c

def Detects (t : ∀ v, Loops (T.F v) v.val R) :=
  ∀ v (Γ : Subgroup (T.F v)), (∃ e : T.F v ≃* T.F v, e ((t v).u .one) ∈ Γ) →
    (∃ g ∈ Γ, (Z v).Separating g) → (Z v).Free Γ → Γ = ⊤

variable {Z}
theorem propagate {a : T.Fixed} (t : ∀ v, Loops (T.F v) v.val R)
    (hd : Detects Z t) (ha : Aux Z B a) (hc : Compatible Z G Fr d M)
    (hp : PowerAt Z Fr B C) :
    Propagates a t (fun q => G q ∧ a.bound < q) Fr (transferBound d 248 B C M) := by
  intro x hx v q hq hg hl hw hr
  obtain ⟨σ,hσ,z,hz⟩ := hw
  let k := v.val.kind
  let v' := a.v k
  have hq' : v'.val.p < q := (a.le k).1.trans_lt hg.2
  have hl' : q < v.val.p := (Nat.le_self_pow (by unfold transferBound; omega) q).trans_lt hl
  obtain ⟨u,hu⟩ := hc x hx q hq hg.1 σ hσ k
  obtain ⟨r,he⟩ := hu v rfl hl'.ne
  obtain ⟨r',he'⟩ := hu v' (a.kind k) hq'.ne'
  obtain ⟨t',ht',hv'⟩ := ha k
  rw [← hz,(Z v').conj,hv'] at he'
  obtain ⟨e',h'⟩ := relabel _ _ he'
  have ht : ∀ b : Eval (Lattice k) (Residue v),
      (Z v).eig (T.residual x v σ) = listValues (fun i => wt b (w k i)) →
      Separates (w k) b ∧ ∀ (s : Finset (Slots k)) (c : ℤ), c.natAbs ≤ C →
        wt b (∑ i ∈ s, w k i)^B = (q : Residue v)^c → ∑ i ∈ s, w k i = 0 := by
    intro b hb
    obtain ⟨e,hh⟩ := relabel _ _ (hb.symm.trans he)
    exact u.transfer r r' (slot_bound k) hq.two_le hl
      (nonzero _ v.val.prime hq hl'.ne) (nonzero _ v'.val.prime hq hq'.ne') e e' hh h' ht'
  apply MonoidHom.range_eq_top.mp
  refine hd v _ hr ?_ ?_
  · obtain ⟨b,hb⟩ := (Z v).jordan (T.residual x v σ)
    exact ⟨_,⟨σ,rfl⟩,b,(ht b hb).1,hb⟩
  · intro P hP hΓ
    obtain ⟨f,hf,hdet⟩ := (Z v).radical P hP _ hΓ
    obtain ⟨b,s,heig,hline,hs,hpos⟩ := hdet ((T.residual x v).rangeRestrict σ)
    obtain ⟨c,hub,hpow⟩ := hp x hx v f hf q hq hl'.ne σ hσ
    rw [hline] at hpow
    have hz' := (ht b heig).2 s c hub hpow
    have h : 0 < Lattice.height (∑ i ∈ s, w k i) := by
      rw [map_sum]
      exact sum_pos hpos hs
    rw [hz',map_zero] at h
    exact lt_irrefl _ h

variable {I : ℕ → Subgroup GQ} {e D : ℕ}

theorem openLine (x : ℚ) (hx : Valid x) (v : Above L)
    (f : (T.residual x v).range →* (Residue v)ˣ) :
    IsOpen ((f.comp (T.residual x v).rangeRestrict).ker : Set GQ) := by
  have h : IsOpen ((T.residual x v).ker : Set GQ) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ ((T.closed v).preimage (T.continuous x hx v))
  refine Subgroup.isOpen_mono ?_ h
  intro g hg
  have hg' : (T.residual x v).rangeRestrict g = 1 := Subtype.ext hg
  rw [MonoidHom.mem_ker,MonoidHom.comp_apply,hg',map_one]

end Tower
end Adelic
