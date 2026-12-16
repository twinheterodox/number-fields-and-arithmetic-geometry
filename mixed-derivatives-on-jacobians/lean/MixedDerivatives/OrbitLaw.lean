module

public import MixedDerivatives.AtMark

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset

open Jet
variable {R K : Type} [CommRing R] [Field K] {p N l g : ℕ}
    {r : Reduction R K p} {x z : Fin g → R} {s : ℕ → ℕ} {F : Fields R}

variable [CharP K p]
open scoped IsMulCommutative

variable {O L : Type} [CommRing O] [Field L] [CharP L p]
    [IsDomain R] [CharZero R] [Field.FG K]

def orbitUnit (p N l : ℕ) (s : ℕ → ℕ) := multiplier p l (weights p N s) (back p N l s)
def startUnit (p N l : ℕ) (s : ℕ → ℕ) := ∏ i ∈ range (l+1), weights p N s i
def corner (p l : ℕ) (F : Fields R) (k : ℕ → ℕ) (u : R) :=
  F.act u (orders F.op (range (l+1)) (shifts p l (fun _ => p-1) k))

omit [IsDomain R] [CharZero R] [Field.FG K] in
theorem Model.units (m : Model N l r x z s F) (L : Type) [Field L] [CharP L p] :
    (startUnit p N l s : L) ≠ 0 ∧ ((orbitUnit p N l s).val : L) ≠ 0 := by
  let : Fact p.Prime := ⟨m.prime⟩
  have ht (i : ℕ) (hi : i ≤ l) : (weights p N s i : L) ≠ 0 := by
    rw [weights_cast L p N s,hwt]
    apply (map_ne_zero_iff _ (RingHom.injective _)).mpr
    intro he
    apply m.tower.unit hi
    rw [hwt,he,map_zero]
  constructor
  · rw [startUnit,Nat.cast_prod]
    exact prod_ne_zero_iff.mpr fun i hi => ht i (Nat.le_of_lt_succ (mem_range.mp hi))
  · rw [← map_natCast (ZMod.castHom (dvd_refl p) L),ZMod.natCast_zmod_val,
      orbitUnit,multiplier,map_mul,map_natCast,map_prod]
    apply mul_ne_zero (m.toShape.back_unit L)
    exact prod_ne_zero_iff.mpr fun i hi => by rw [map_natCast];exact ht i (mem_range.mp hi).le

theorem Model.generic (m : Model N l r x z s F)
    (d : ℕ → R) (hd : ∀ i ≤ l, ∀ j, F.field i (d j) = 0) (v : R) (k : ℕ → ℕ) :
    ∃ y : R, corner p l F k (integralForm N x z d v (F.field 0)) =
      (p:R)^(cost p (range (l+1)) k) * y ∧
      r.map y = r.map (-d (s (l+1)) * (startUnit p N l s:R) *
        ((orbitUnit p N l s).val : R)^(∑ i ∈ range (l+1), k i)) := by
  let : Fact p.Prime := ⟨m.prime⟩
  have hp : 3 ≤ p := by
    have := m.large
    have := m.hol 0 (by omega)
    have := m.positive 0 (by omega)
    omega
  obtain ⟨y,hy,he⟩ := orbit p l F.op _ m.prime m.short_rule m.last_rule _
    m.long_rule _ _ _ (m.cartier d hd v) hp k
  refine ⟨y,hy,?_⟩
  rw [he,map_mul,map_mul,map_neg,map_natCast,map_pow,map_natCast,
    ← map_natCast (ZMod.castHom (dvd_refl p) K) (orbitUnit p N l s).val,
    ZMod.natCast_zmod_val,startUnit,Nat.cast_prod]
  rfl

omit [CharP L p] in
theorem Model.at_mark (m : Model N l r x z s F) (t : Mark p F O) (q : Reduction O L p)
    (d : ℕ → R) (hd : ∀ i ≤ l, ∀ j, F.field i (d j) = 0) (v : R)
    (hr : integralForm N x z d v (F.field 0) ∈ t.regular)
    (hc : d (s (l+1)) ∈ t.regular) (k : ℕ → ℕ) :
    ∃ y : O, t.atPoint (corner p l F k (integralForm N x z d v (F.field 0))) =
      (p:O)^(cost p (range (l+1)) k) * y ∧
      q.map y = -q.map (t.atPoint (d (s (l+1)))) * (startUnit p N l s:L) *
        ((orbitUnit p N l s).val : L)^(∑ i ∈ range (l+1), k i) := by
  obtain ⟨y,hy,he⟩ := m.generic d hd v k
  have ha := natCast_mem t.regular (startUnit p N l s)
  have hb := natCast_mem t.regular (orbitUnit p N l s).val
  have hj := t.regular.mul_mem (t.regular.neg_mem hc) ha
  have hk := t.regular.pow_mem hb (∑ i ∈ range (l+1), k i)
  obtain ⟨u,hu,hu'⟩ := t.descend_value r q (t.orders_mem _ _ hr)
    (t.regular.mul_mem hj hk) hy he
  refine ⟨u,hu,?_⟩
  rw [hu',t.at_mul hj hk,t.at_mul (t.regular.neg_mem hc) ha,t.at_neg hc,t.at_pow hb,
    t.at_nat,t.at_nat,map_mul,map_mul,map_neg,map_pow,map_natCast,map_natCast]

theorem Model.exact_mark [IsDomain O] [CharZero O] (m : Model N l r x z s F)
    (t : Mark p F O) (q : Reduction O L p)
    (d : ℕ → R) (hd : ∀ i ≤ l, ∀ j, F.field i (d j) = 0) (v : R)
    (hr : integralForm N x z d v (F.field 0) ∈ t.regular)
    (hc : d (s (l+1)) ∈ t.regular) (k : ℕ → ℕ) :
    Exact p (cost p (range (l+1)) k)
      (t.atPoint (corner p l F k (integralForm N x z d v (F.field 0)))) ↔
      ¬ (p:O) ∣ t.atPoint (d (s (l+1))) := by
  obtain ⟨y,hy,he⟩ := m.at_mark t q d hd v hr hc k
  rw [hy,value p _ q.map (Nat.cast_ne_zero.mpr m.prime.ne_zero) q.kernel,he,← q.kernel]
  simp [(m.units L).1,(m.units L).2]
end MixedDerivatives
