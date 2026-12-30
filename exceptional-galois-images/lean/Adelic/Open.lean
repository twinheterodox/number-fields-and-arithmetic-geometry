module

public import Adelic.Functors

@[expose] public section
noncomputable section
namespace Adelic.Tower

variable {w : Weights} {L D : ℕ} {T : Tower L} {K : Type} [Group K] [Finite K]
  {Z : ∀ v, RootData w v (T.F v)} {I : ℕ → Subgroup GQ} {Fr : ℚ → ℕ → GQ → Prop}
  {V : Set ℚ} {res : GQ →* K}

/-- The finite quotient is Gal(K/ℚ). Only the open of the projective
comparison carries the flag and lattice data. -/
structure OnOpen (Z : ∀ v, RootData w v (T.F v)) (I : ℕ → Subgroup GQ)
    (Fr : ℚ → ℕ → GQ → Prop) (V : Set ℚ) (res : GQ →* K) (D : ℕ) where
  inside : ∀ x q σ, Fr x q σ → x ∈ V
  inertia : InertiaOrders I
  tame : ∀ v : Above L, Tame (I v.val.p) v.val.p
  χ : ∀ v : Above L, GQ →* (Residue v)ˣ
  cont : ∀ v, IsOpen ((χ v).ker : Set GQ)
  unram : ∀ v, ∀ p, p.Prime → p ≠ v.val.p → I p ≤ (χ v).ker
  frob : ∀ v, ∀ x, Valid x → ∀ q, q.Prime → q ≠ v.val.p →
    ∀ σ, Fr x q σ → (χ v σ : Residue v) = q
  realizations : ∀ x, Valid x → x ∈ V → ∀ v, ∀ f, (Z v).line (T.residual x v).range f →
    ∃ n i, n ≤ 58 ∧ i ≤ 248 ∧ (∀ p, p.Prime → p ≠ v.val.p → ∀ σ ∈ I p, res σ = 1 →
      OnLattice D n i (f ((T.residual x v).rangeRestrict σ))) ∧
      Nonempty (AtCoefficient (tame v) (Nat.card K) D n i
        (f.comp (T.residual x v).rangeRestrict) (χ v))

theorem OnOpen.powerAt (U : OnOpen Z I Fr V res D)
    (hl : inertiaPower (Nat.card K) D*(2*halfWidth) < L) :
    PowerAt Z Fr (inertiaPower (Nat.card K) D) (inertiaPower (Nat.card K) D * halfWidth) := by
  intro x hx v f hf q hq hn σ hσ
  obtain ⟨n,i,hd,hi,away,⟨a⟩⟩ := U.realizations x hx (U.inside x q σ hσ) v f hf
  have hp := v.property
  have ho := openLine x hx v f
  obtain ⟨c,hc,h⟩ := bounded_power U.inertia v.val.prime Nat.card_pos (by omega) ho
    (U.cont v) (fun p hpr he => restrict_line res _ _ (away p hpr he)) (U.unram v)
    (a.localData hi hd ho (U.cont v))
  refine ⟨c,hc,?_⟩
  have hz := congrArg Units.val (h σ)
  rw [Units.val_pow_eq_pow_val,Units.val_zpow_eq_zpow_val,U.frob v x hx q hq hn σ hσ] at hz
  exact hz

end Adelic.Tower
