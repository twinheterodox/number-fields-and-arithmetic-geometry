module

public import MockCoefficients.PeriodRank
public import MockCoefficients.Single

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Eigenforms
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
open Finset Filter UpperHalfPlane
open scoped Classical ComplexConjugate ModularForm Modular
variable {r M N : ℕ}

open Arithmetic Jet Arcs Coordinates
variable {w d e m : ℕ} {F G : ℂ → ℂ} {K : IntermediateField ℚ ℂ}
variable [NeZero N] {g : CuspSpace N r} {i : Copy r N}

def oneActive (g : CuspSpace N r) (i : Copy r N) : Prop :=
  ∀ k, (eigenBasis N r).repr g k ≠ 0 ↔ k = i

theorem oneActive.of_smul {c : ℂ} (hc : c ≠ 0) (i : Copy r N) :
    oneActive (c • eigenBasis N r i) i := by
  intro k
  simp [Finsupp.single_apply,hc,eq_comm]

theorem oneActive.only (h : oneActive g i) : onlyCM g ↔ CM i.f := by
  refine ⟨fun hs => hs i ((h i).mpr rfl),?_⟩
  intro hi k hk
  rwa [(h k).mp hk]

theorem oneActive.label (h : oneActive g i) (j : ActiveClass g) : tag i = some j.val := by
  obtain ⟨k,hk,he⟩ := j.property
  rw [paired_coordinate] at he
  rw [← (h _).mp he,tag_bar]
  exact hk

theorem oneActive.unique (h : oneActive g i) (hn : ¬ CM i.f) :
    ∃ j : ActiveClass g, ∀ k : ActiveClass g, k = j := by
  cases ht : tag i with
  | none => exact (hn ((tag_none i).mp ht)).elim
  | some j =>
    have he := (active_class_iff g j).mpr ⟨i,(tag_some i j).mp ht,(h i).mpr rfl⟩
    exact ⟨⟨j,he⟩,fun k => Subtype.ext (Option.some.inj ((h.label k).symm.trans ht))⟩

theorem oneActive.support (h : oneActive g i) {B : ActiveClass g → CuspSpace N r}
    (hs : exactSupport g B) (j : ActiveClass g) :
    ∃ c : ℂ, c ≠ 0 ∧ B j = c • eigenBasis N r i.bar := by
  have he (k : Copy r N) : (eigenBasis N r).repr (B j) k ≠ 0 ↔ k = i.bar := by
    rw [hs j k,h k.bar]
    constructor
    · rintro ⟨_,hk⟩
      rw [← hk,k.bar_bar]
    · rintro rfl
      exact ⟨(tag_some _ _).mp ((tag_bar _).trans (h.label j)),i.bar_bar⟩
  refine ⟨_,(he i.bar).mpr rfl,?_⟩
  apply (eigenBasis N r).repr.injective
  ext k
  by_cases hk : k = i.bar
  · subst k
    simp
  have hz := not_not.mp (mt (he k).mp hk)
  simp [hk,hz]

theorem oneActive.row (h : oneActive g i) {B : ActiveClass g → CuspSpace N r}
    (hs : exactSupport g B) (j : ActiveClass g) (n : ℕ) :
    cuspRows N r (B j) (i.d*(n+1)-1) ≠ 0 ↔ i.f.a (n+1) ≠ 0 := by
  obtain ⟨c,hc,hj⟩ := h.support hs j
  rw [hj,map_smul,Pi.smul_apply,smul_eq_mul]
  change c * coeff (eigenBasis N r i.bar) (i.d*(n+1)-1+1) ≠ 0 ↔ _
  rw [Nat.sub_add_cancel (Nat.mul_pos i.pos (Nat.succ_pos n)),eigenBasis_apply,i.bar.fourier]
  change c * (if i.d ∣ i.d*(n+1) then i.f.bar.a (i.d*(n+1)/i.d) else 0) ≠ 0 ↔ _
  rw [ite_eq_left (dvd_mul_right ..),Nat.mul_div_cancel_left _ i.pos,i.f.bar_a]
  simp [hc]

end Eigenforms
end MockCoefficients
