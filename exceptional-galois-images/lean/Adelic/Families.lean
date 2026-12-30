module

public import Adelic.Projector

@[expose] public section
noncomputable section
namespace Adelic

/-- External inputs at the two types. The bounds, bad primes, comparison
field, open, inertia and Frobenius conventions are fixed before the choice
of threshold. A model is specified on every sufficiently far tail. -/
structure Families where
  b : Marking
  w : Weights
  R : ℕ
  D : ℕ
  B : ℕ
  S : ℕ
  positive : 0 < S
  K : Type
  [group : Group K]
  [finite : Finite K]
  res : GQ →* K
  I : ℕ → Subgroup GQ
  G : ℕ → Prop
  primes : SplitPrimes G
  V : Set ℚ
  Fr : ℚ → ℕ → GQ → Prop
  frames : ∀ k : Kind, Packet k
  start : ℕ
  models : ∀ L, start ≤ L → Models b w R L
  geometry : ∀ L (h : start ≤ L) (a : Actions (models L h)),
    (∀ k, (frames k).Projects) → ModelsOverU a I G Fr S B
  comparison : ∀ L (h : start ≤ L) (a : Actions (models L h)),
    (∀ k, (frames k).Projects) → ComparisonData a I G Fr V res D

attribute [instance] Families.group Families.finite

namespace Families
variable (Y : Families) {L : ℕ}

theorem result (h : Y.start ≤ L) (hl : 2 ≤ L) (hr : Y.R^2 ≤ L)
    (hu : inertiaPower (Nat.card Y.K) Y.D*(2*halfWidth) < L) (hs : Spanning Y.b L)
    (a : Actions (Y.models L h)) : (specialize a).Conclusion := by
  let P := Y.models L h
  have hp := fun k => (Y.frames k).projects
  let c := Y.geometry L h a hp
  let u := Y.comparison L h a hp
  let t : ∀ v, Loops ((specialize a).F v) v.val Y.R := fun v => (P v).h.loops
  have hd : Tower.Detects (rootTables a) t :=
    Tower.detection (fun v => (P v).chevalley) hr t
  obtain ⟨aux,ha⟩ := Tower.choose_aux (rootTables a) (power_pos (Nat.card_pos (α := Y.K)) Y.D)
  exact Tower.combine aux t Y.positive hl hr c.contact (fun v => (P v).U.test)
    (Y.primes.above aux.bound).many
    (Tower.supply (fun v g q hq hg hv => c.twist hs v g q hq hg.1 hv))
    (Tower.propagate t hd ha (Tower.compatible _ _ _ (points u.special)) (u.powerAt hu))

end Families
end Adelic
