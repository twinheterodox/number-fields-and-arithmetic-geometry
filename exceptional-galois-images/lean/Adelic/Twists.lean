module

public import Adelic.Ranges

@[expose] public section
noncomputable section
namespace Adelic
open Filter Finset

/-- Only a lower bound in dyadic intervals for the fixed field is needed. -/
def SplitPrimes (G : ℕ → Prop) : Prop :=
  ∃ c : ℕ, ∀ᶠ Y : ℕ in atTop, ∃ P : Finset ℕ, Y ≤ c*bits Y*P.card ∧
    ∀ q ∈ P, q.Prime ∧ G q ∧ Y ≤ q ∧ q ≤ 2*Y

theorem SplitPrimes.many {G : ℕ → Prop} (h : SplitPrimes G) : Sieve.Many G := by
  obtain ⟨c,hc⟩ := h
  filter_upwards [hc,(((Slow.const c).mul Slow.length).pow 2).small,
    eventually_gt_atTop 0] with Y hy hl hp
  obtain ⟨P,hh,hP⟩ := hy
  refine ⟨P,Nat.le_of_mul_le_mul_left ?_ hp,hP⟩
  rw [← sq]
  exact (Nat.pow_le_pow_left hh 2).trans (by rw [mul_pow]; exact Nat.mul_le_mul_right _ hl)

namespace Tower
variable {L : ℕ} (T : Tower L)

/-- Point data on a compactified twist. Bad base points include infinity
and every residue not in the chosen open curve. -/
structure Twist (Fr : ℚ → ℕ → GQ → Prop) (B : ℕ) (v : Above L) (g : T.F v) (q : ℕ) where
  P : Type
  [pts : Fintype P]
  genus : ℕ
  ram : Fin 3 → ℕ
  defect : ∀ i, ram i ≤ T.sizeF v
  hurwitz : 2*genus + 2*T.sizeF v = 2 + ∑ i, ram i
  weil : (q : ℝ) + 1 ≤ Fintype.card P + 2*genus*Real.sqrt q
  bad : Finset (Option (ZMod q))
  boundary : none ∈ bad
  removed : bad.card ≤ B
  base : P → Option (ZMod q)
  coord : P → T.F v
  fibre : Function.Injective (fun p => (base p,coord p))
  fro : ZMod q → T.F v
  twisted : ∀ p z, base p = some z → some z ∉ bad → g * coord p = coord p * fro z
  specialize : ∀ z, some z ∉ bad → ∀ x, Valid x → Sieve.Hit {z} x →
    ∃ σ, Fr x q σ ∧ ∃ b : T.F v, b⁻¹ * fro z * b = T.residual x v σ

attribute [instance] Twist.pts

variable {T} {Fr : ℚ → ℕ → GQ → Prop} {B : ℕ} {v : Above L} {g : T.F v} {q : ℕ}

namespace Twist
variable (U : T.Twist Fr B v g q)

def matchSet [NeZero q] : Finset (ZMod q) := by
  classical
  exact univ.filter fun z => some z ∉ U.bad ∧ ∃ p, U.base p = some z

theorem gives [NeZero q] (x : ℚ) (hx : Valid x) (hh : Sieve.Hit U.matchSet x) :
    T.Found Fr v g q x := by
  classical
  obtain ⟨hd,z,hz,he⟩ := hh
  obtain ⟨hb,p,hp⟩ := (mem_filter.mp hz).2
  obtain ⟨σ,hσ,b,hb'⟩ := U.specialize z hb x hx ⟨hd,z,mem_singleton_self _,he⟩
  refine ⟨σ,hσ,U.coord p * b,?_⟩
  have hf := U.twisted p z hp hb
  rw [← hb',mul_inv_rev,mul_assoc _ g,← mul_assoc g,hf]
  group

theorem count [NeZero q] : Fintype.card U.P ≤ (B+U.matchSet.card)*T.sizeF v := by
  classical
  let R := U.bad ∪ U.matchSet.image some
  have hR (p : U.P) : U.base p ∈ R := by
    by_cases he : U.base p ∈ U.bad
    · exact mem_union_left _ he
    cases hp : U.base p with
    | none => exact mem_union_left _ U.boundary
    | some z =>
      rw [hp] at he
      exact mem_union_right _ (mem_image.mpr
        ⟨z,mem_filter.mpr ⟨mem_univ _,he,p,hp⟩,rfl⟩)
  let f (p : U.P) : R × T.F v := (⟨U.base p,hR p⟩,U.coord p)
  have h : Function.Injective f := by
    intro p p' he
    exact U.fibre (congrArg (fun y : R × T.F v => (y.1.val,y.2)) he)
  have he := Nat.card_le_card_of_injective f h
  rw [Nat.card_prod,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card (α := R),
    Fintype.card_coe] at he
  exact he.trans (Nat.mul_le_mul_right _ ((card_union_le _ _).trans
    (Nat.add_le_add U.removed card_image_le)))

theorem genus_le : 2*U.genus ≤ 3*T.sizeF v := by
  have h : (∑ i, U.ram i) ≤ 3*T.sizeF v := by
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => U.defect i)
  have hp : 0 < T.sizeF v := Nat.card_pos
  have := U.hurwitz
  omega

end Twist

def threshold (B : ℕ) := (2*(B+3))^2

theorem threshold_two (B : ℕ) : 2 ≤ threshold B := by
  unfold threshold
  exact le_trans (by omega) (Nat.le_self_pow (by decide : 2 ≠ 0) (2*(B+3)))

theorem error_bound {g r : ℝ} (hg : 0 ≤ g) (hr : 1 ≤ r)
    (hl : (2*((B:ℝ)+3))^2*g^2 < r^2) :
    (B:ℝ)*g + 3*g*r ≤ r^2/2 := by
  have hu : 2*((B:ℝ)+3)*g ≤ r := by
    rw [← mul_pow] at hl
    nlinarith
  have hb : (B:ℝ)*g ≤ B*g*r := le_mul_of_one_le_right (by positivity) hr
  nlinarith only [hb,mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ r)]

theorem Twist.density [NeZero q] (U : T.Twist Fr B v g q)
    (hl : threshold B * (T.sizeF v)^2 < q) :
    q ≤ (threshold B * T.sizeF v) * U.matchSet.card := by
  let d := T.sizeF v
  let m := U.matchSet.card
  have hr : 1 ≤ Real.sqrt (q:ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast (NeZero.pos q)
  have he := error_bound (B := B) (g := (d:ℝ)) (by positivity) hr (by
    rw [Real.sq_sqrt (by positivity)]
    exact_mod_cast hl)
  rw [Real.sq_sqrt (by positivity)] at he
  have hc : (Fintype.card U.P : ℝ) ≤ ((B:ℝ)+m)*d := by exact_mod_cast U.count
  have hg : (2:ℝ)*U.genus ≤ 3*d := by exact_mod_cast U.genus_le
  have hq : (q:ℝ) ≤ 2*d*m := by
    nlinarith only [U.weil,hc,he,mul_le_mul_of_nonneg_right hg (Real.sqrt_nonneg (q:ℝ))]
  exact (show q ≤ 2*d*m by exact_mod_cast hq).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (threshold_two _)))

theorem supply {G : ℕ → Prop}
    (h : ∀ (v : Above L) (g : T.F v) (q : ℕ), q.Prime → G q → v.val.p < q →
      Nonempty (T.Twist Fr B v g q)) : T.Supply G Fr (threshold B) := by
  intro v g q hp hq hv hl
  have : NeZero q := ⟨hp.ne_zero⟩
  obtain ⟨U⟩ := h v g q hp hq hv
  exact ⟨U.matchSet,U.density hl,U.gives⟩

end Tower
end Adelic
