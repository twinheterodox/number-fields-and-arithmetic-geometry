module

public import Adelic.Assembly
public import Adelic.Boxes

@[expose] public section
noncomputable section
namespace Adelic
open Finset Filter

def Meets {Γ F : Type} [Group Γ] [Group F] (f : Γ →* F) (g : F) : Prop :=
  ∃ a : F, a⁻¹ * g * a ∈ f.range

/-- Parameterize all conjugates by left cosets. If they cover G,
the parameterization is a bijection, so look at the fibre of one. -/
theorem jordan {Γ F : Type} [Group Γ] [Group F] [Finite F] (f : Γ →* F)
    (h : ∀ g, Meets f g) : Function.Surjective f := by
  classical
  let H := f.range
  let rep (q : F ⧸ H) := Quotient.out q
  let φ : ((F ⧸ H) × H) → F := fun i => rep i.1 * (i.2 : F) * (rep i.1)⁻¹
  have ho (q : F ⧸ H) : (rep q : F ⧸ H) = q := Quotient.out_eq q
  have hs : Function.Surjective φ := by
    intro g
    obtain ⟨a,ha⟩ := h g
    let b := rep (a : F ⧸ H)
    have hb : b⁻¹ * a ∈ H := QuotientGroup.eq.mp (ho _)
    have hh : b⁻¹ * g * b ∈ H := by
      convert H.mul_mem (H.mul_mem hb ha) (H.inv_mem hb) using 1
      group
    refine ⟨(a,⟨_,hh⟩),?_⟩
    change b * (b⁻¹*g*b) * b⁻¹ = g
    group
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite (F ⧸ H)
  have hd : Fintype.card ((F ⧸ H) × H) = Fintype.card F := by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_prod,
      ← H.index_eq_card,H.index_mul_card]
  have hi := ((Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hs,hd⟩).1
  intro g
  have he : ((1:F) : F ⧸ H) = (g : F ⧸ H) :=
    congrArg Prod.fst (hi (a₁ := (↑(1:F),1)) (a₂ := (↑g,1)) (by simp [φ]))
  have hg := QuotientGroup.eq.mp he
  change g ∈ H
  simpa only [inv_one,one_mul] using hg

namespace Tower
variable {L : ℕ} (T : Tower L)

def sizeF (v : Above L) := Nat.card (T.F v)

abbrev Below (L M : ℕ) := {v : Above L // v.val.p ≤ M}

def encode {M : ℕ} (v : Below L M) : Kind × Fin (M+1) :=
  (v.val.val.kind,⟨v.val.val.p,Nat.lt_succ_of_le v.property⟩)

theorem inject {M : ℕ} : Function.Injective (encode (L := L) (M := M)) := by
  rintro ⟨⟨⟨k,p,hp⟩,ha⟩,hb⟩ ⟨⟨⟨l,q,hq⟩,hc⟩,hd⟩ he
  simp only [encode,Prod.mk.injEq,Fin.mk.injEq] at he
  obtain ⟨rfl,rfl⟩ := he
  rfl

instance belowFinite {M : ℕ} : Finite (Below L M) := Finite.of_injective _ inject

abbrev Tests (M : ℕ) := (v : Below L M) × T.F v.val

def testsBound (M : ℕ) := Fintype.card Kind * (M+1) * M^248

theorem size_le {M : ℕ} (v : Below L M) : T.sizeF v.val ≤ M^248 := by
  rw [sizeF,T.orders]
  have h := order_upper v.val.val.kind v.val.val.p
  have hd : v.val.val.kind.dim ≤ 248 := by cases v.val.val.kind <;> decide
  exact (h.trans (Nat.pow_le_pow_right v.val.val.prime.pos hd)).trans
    (Nat.pow_le_pow_left v.property _)

theorem tests_le (M : ℕ) : Nat.card (T.Tests M) ≤ testsBound M := by
  let _ := Fintype.ofFinite (Below L M)
  have h := Fintype.card_le_of_injective (encode (L := L) (M := M)) inject
  rw [Fintype.card_prod,Fintype.card_fin] at h
  rw [Tests,Nat.card_sigma]
  refine (sum_le_sum (s := univ) fun v _ => T.size_le v).trans ?_
  rw [sum_const,card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ h

/-- Residue supply with fully uniform constants, for every group element. -/
def Classes (G : ℕ → Prop) (C : ℕ) : Prop :=
  ∀ (v : Above L) (g : T.F v) (q : ℕ), q.Prime → G q → v.val.p < q →
    C*(T.sizeF v)^2 < q → ∃ R : Finset (ZMod q), q ≤ (C*T.sizeF v)*R.card ∧
      ∀ x, Valid x → Sieve.Hit R x → Meets (T.residual x v) g

theorem lower_range {C : ℕ} {G : ℕ → Prop} {M : ℕ → ℕ} (hg : Sieve.Many G)
    (hc : T.Classes G C) (hm : Slow M) :
    Negligible (fun N x => ∃ v : Above L, v.val.p ≤ M N ∧
      ¬ Function.Surjective (T.residual x v)) := by
  let _ : ∀ n, Fintype (T.Tests (M n)) := fun _ => Fintype.ofFinite _
  have hs := hm.pow 248
  have hk := (Slow.const C).mul hs
  have hb := ((Slow.const (Fintype.card Kind)).mul (hm.add (Slow.const 1))).mul hs
  have hh := (hm.add ((Slow.const C).mul (hs.pow 2))).add (Slow.const 1)
  let W (N : ℕ) (i : T.Tests (M N)) (x : ℚ) := Meets (T.residual x i.1.val) i.2
  have ht (N : ℕ) : Fintype.card (T.Tests (M N)) ≤ testsBound (M N) := by
    rw [← Nat.card_eq_fintype_card]
    exact T.tests_le _
  refine (Sieve.sieve hg hk hb hh W ht ?_).sub ?_
  · intro N i q hp hq hl _
    have hv := i.1.property
    have he := T.size_le i.1
    have ho := Nat.mul_le_mul_left C (Nat.pow_le_pow_left he 2)
    obtain ⟨R,hr,hr'⟩ := hc i.1.val i.2 q hp hq (by omega) (by omega)
    exact ⟨R,hr.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C he)),hr'⟩
  · filter_upwards with N x _ _
    rintro ⟨v,hv,h⟩
    by_contra! he
    exact h (jordan _ (fun g => he ⟨⟨v,hv⟩,g⟩))

end Tower
end Adelic
