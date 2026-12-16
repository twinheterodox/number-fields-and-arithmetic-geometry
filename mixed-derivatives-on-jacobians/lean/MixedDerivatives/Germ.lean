module

public import MixedDerivatives.Regular

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset

open Jet
variable {R K : Type} [CommRing R] [Field K] {p N l g : ℕ}
    {r : Reduction R K p} {x z : Fin g → R} {s : ℕ → ℕ} {F : Fields R}

variable {O : Type} [CommRing O] {y : Fin g → R}

/-- Ordered affine coordinates with coefficients in the constant subring B. -/
def polynomials (B : Subring R) (x y : Fin g → R) : Subring R :=
  Subring.closure ((B : Set R) ∪ Set.range x ∪ Set.range y)

/-- Presentation of a local ring of integral rational functions on the ordered divisor chart.
The generic ring R is its localization at the vertical prime (p). -/
structure Germ (p N : ℕ) (x y : Fin g → R) (O : Type) [CommRing O] where
  B : Subring R
  U : Subring R
  val : U →+* O
  relation : ∀ i, y i ^ 2 = x i ^ N - 1
  base : B ≤ U
  abscissas : ∀ i, x i ∈ U
  ordinates : ∀ i, y i ∈ U
  distinct : ∀ i j, i ≠ j → invertibleAt U (x i-x j)
  odd : invertibleAt U 2
  regular : ∀ u ∈ U, ∃ a ∈ polynomials B x y, invertibleAt U a ∧
    a*u ∈ polynomials B x y
  special : Prime (p : U)
  generic : ∀ a : R, ∃ b : U, ¬ (p:U) ∣ b ∧ (b:R)*a ∈ U

namespace Germ
variable (t : Germ p N x y O)

theorem inc : polynomials t.B x y ≤ t.U := by
  apply Subring.closure_le.mpr
  rintro _ ((hb|⟨i,rfl⟩)|⟨i,rfl⟩)
  · exact t.base hb
  · exact t.abscissas i
  · exact t.ordinates i

theorem sat [IsDomain R] [CharZero R] (hp : p.Prime) (a : R) (ha : (p:R)*a ∈ t.U) :
    a ∈ t.U := by
  obtain ⟨b,hb,hb'⟩ := t.generic a
  let v : t.U := ⟨(p:R)*a,ha⟩
  have hv : (p:t.U) ∣ b*v := by
    refine ⟨⟨(b:R)*a,hb'⟩,Subtype.ext ?_⟩
    change (b:R)*((p:R)*a) = ((p:t.U):R)*((b:R)*a)
    rw [Subring.coe_natCast,mul_left_comm]
  obtain ⟨w,hw⟩ := (t.special.dvd_or_dvd hv).resolve_left hb
  have he : (p:R)*a = (p:R)*(w:R) := by
    have := congrArg (fun u : t.U => (u:R)) hw
    simpa only [Subring.coe_mul,Subring.coe_natCast,v] using this
  rw [mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero : (p:R) ≠ 0) he]
  exact w.property

theorem polynomial_rule (D : Derivation ℤ R R) (hc : ∀ b ∈ t.B, D b = 0)
    (hx : ∀ i, D (x i) ∈ t.U) (hy : ∀ i, D (y i) ∈ t.U)
    (a : R) (ha : a ∈ polynomials t.B x y) : D a ∈ t.U := by
  unfold polynomials at ha
  induction ha using Subring.closure_induction with
  | mem a h =>
    rcases h with ((hb|⟨i,rfl⟩)|⟨i,rfl⟩)
    · rw [hc a hb];exact t.U.zero_mem
    · exact hx i
    · exact hy i
  | zero => rw [map_zero]; exact t.U.zero_mem
  | one => rw [D.map_one_eq_zero]; exact t.U.zero_mem
  | add a b _ _ ha hb => rw [map_add]; exact t.U.add_mem ha hb
  | neg a _ h => rw [map_neg]; exact t.U.neg_mem h
  | mul a b ha hb h₁ h₂ =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact t.U.add_mem (t.U.mul_mem (t.inc ha) h₂) (t.U.mul_mem (t.inc hb) h₁)

theorem stable [IsDomain R] {a : ℕ} (D : Derivation ℤ R R)
    (hc : ∀ b ∈ t.B, D b = 0) (hs : N = 2*g+1)
    (hz : ∀ i, z i*y i = 1) (hd : dualAt N a x z D) (u : R) (hu : u ∈ t.U) :
    D u ∈ t.U := by
  have ht := dual_mem D hs hd t.abscissas t.distinct
  have hx (i : Fin g) : D (x i) ∈ t.U := by
    have h := t.U.mul_mem (t.ordinates i) (ht i)
    rwa [← mul_assoc,mul_comm (y i),hz,one_mul] at h
  have hy (i : Fin g) : D (y i) ∈ t.U := by
    apply cancel_mem t.odd
    rw [ordinate_rule D (t.relation i) (hz i)]
    exact t.U.mul_mem (t.U.mul_mem (natCast_mem _ _) (t.U.pow_mem (t.abscissas i) _)) (ht i)
  have h := t.polynomial_rule D hc hx hy
  obtain ⟨b,hb,hi,hbu⟩ := t.regular u hu
  have hh := h _ hbu
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul] at hh
  have hj := t.U.sub_mem hh (t.U.mul_mem hu (h b hb))
  rw [add_sub_cancel_right] at hj
  exact cancel_mem hi hj

def mark [IsDomain R] [CharZero R] (hp : p.Prime) (hs : N = 2*g+1)
    (hz : ∀ i, z i*y i = 1) (hd : ∀ i, dualAt N (s i) x z (F.field i))
    (hc : ∀ i, ∀ b ∈ t.B, F.field i b = 0) :
    Mark p F O :=
  ⟨t.U,t.val,t.sat hp,fun i => t.stable _ (hc i) hs hz (hd i)⟩
end Germ
end MixedDerivatives
