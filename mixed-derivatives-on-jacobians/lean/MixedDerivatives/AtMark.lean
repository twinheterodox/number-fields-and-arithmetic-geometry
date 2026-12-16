module

public import MixedDerivatives.InitialValue

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset

open Jet
open scoped IsMulCommutative
variable {R O : Type} [CommRing R] [CommRing O] {p : ℕ} {F : Fields R}

/-- The ring of functions regular at a mark and its specialization. -/
structure Mark (p : ℕ) (F : Fields R) (O : Type) [CommRing O] where
  regular : Subring R
  value : regular →+* O
  saturated : ∀ x, (p:R)*x ∈ regular → x ∈ regular
  stable : ∀ i x, x ∈ regular → F.field i x ∈ regular

namespace Mark
variable (t : Mark p F O)

open Classical in
def atPoint (x : R) : O := if h : x ∈ t.regular then t.value ⟨x,h⟩ else 0

theorem at_mem {x : R} (hx : x ∈ t.regular) :
    t.atPoint x = t.value ⟨x,hx⟩ := by rw [atPoint,dite_eq_left hx]

theorem at_mul {x y : R} (hx : x ∈ t.regular) (hy : y ∈ t.regular) :
    t.atPoint (x*y) = t.atPoint x * t.atPoint y := by
  rw [t.at_mem (t.regular.mul_mem hx hy),t.at_mem hx,t.at_mem hy,← map_mul]; rfl

theorem at_sub {x y : R} (hx : x ∈ t.regular) (hy : y ∈ t.regular) :
    t.atPoint (x-y) = t.atPoint x - t.atPoint y := by
  rw [t.at_mem (t.regular.sub_mem hx hy),t.at_mem hx,t.at_mem hy,← map_sub]; rfl

theorem at_nat (n : ℕ) : t.atPoint (n:R) = (n:O) := by
  rw [t.at_mem (natCast_mem t.regular n), ← map_natCast t.value n]; rfl

theorem at_pow {x : R} (hx : x ∈ t.regular) (n : ℕ) :
    t.atPoint (x^n) = t.atPoint x ^ n := by
  rw [t.at_mem (t.regular.pow_mem hx n),t.at_mem hx,← map_pow]; rfl

theorem at_neg {x : R} (hx : x ∈ t.regular) : t.atPoint (-x) = -t.atPoint x := by
  rw [t.at_mem (t.regular.neg_mem hx),t.at_mem hx,← map_neg]; rfl

theorem iter_mem (i n : ℕ) {x : R} (hx : x ∈ t.regular) :
    (F.field i)^[n] x ∈ t.regular := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact t.stable i _ ih

theorem orders_mem (s : Finset ℕ) (n : ℕ → ℕ) {x : R} (hx : x ∈ t.regular) :
    F.act x (orders F.op s n) ∈ t.regular := by
  induction s using Finset.induction_on with
  | empty => simpa only [orders,prod_empty] using! hx
  | @insert i s h ih =>
    unfold orders at *
    rw [prod_insert h,F.act_mul,F.act_pow]
    exact t.iter_mem _ _ ih

theorem cancel (b : ℕ) {x : R} (h : (p:R)^b*x ∈ t.regular) : x ∈ t.regular := by
  induction b with
  | zero => simpa using h
  | succ b ih =>
    rw [pow_succ',mul_assoc] at h
    exact ih (t.saturated _ h)

theorem specializes {K : Type} [Field K] (r : Reduction R K p)
    {L : Type} [Field L] (q : Reduction O L p) {x c : R} (hx : x ∈ t.regular)
    (hc : c ∈ t.regular) (he : r.map x = r.map c) :
    q.map (t.atPoint x) = q.map (t.atPoint c) := by
  obtain ⟨u,hu⟩ := (r.kernel (x-c)).mp (by rw [map_sub,he,sub_self])
  have hh := t.saturated u (by rw [← hu];exact t.regular.sub_mem hx hc)
  rw [← sub_eq_zero,← map_sub,← t.at_sub hx hc,q.kernel,hu,
    t.at_mul (natCast_mem t.regular p) hh,t.at_nat]
  exact dvd_mul_right ..

theorem descend_value {K : Type} [Field K] (r : Reduction R K p)
    {L : Type} [Field L] (q : Reduction O L p) {x c y : R} {b : ℕ}
    (hx : x ∈ t.regular) (hc : c ∈ t.regular)
    (h : x = (p:R)^b*y) (he : r.map y = r.map c) :
    ∃ u : O, t.atPoint x = (p:O)^b*u ∧ q.map u = q.map (t.atPoint c) := by
  have hy := t.cancel b (x:=y) (by rw [← h];exact hx)
  refine ⟨t.atPoint y,?_, t.specializes r q hy hc he⟩
  rw [h,t.at_mul (t.regular.pow_mem (natCast_mem t.regular p) b) hy,
    t.at_pow (natCast_mem t.regular p),t.at_nat]
end Mark
end MixedDerivatives
