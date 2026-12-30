module

public import Adelic.Digits
public import Mathlib.Topology.Algebra.OpenSubgroup

@[expose] public section
noncomputable section
namespace Adelic

variable {κ : Type} [CommGroup κ] {ℓ B D : ℕ}

/-- With all finite inertia subgroups fixed, the form of the
discriminant theorem used for the global character. -/
def UnramifiedTrivial (I : ℕ → Subgroup GQ) (κ : Type) [CommGroup κ] : Prop :=
  ∀ f : GQ →* κ, IsOpen (f.ker : Set GQ) →
    (∀ p : ℕ, p.Prime → I p ≤ f.ker) → ∀ σ, f σ = 1

/-- Generation of finite tame quotients, and Frobenius conjugation
modulo wild inertia. -/
structure Tame (J : Subgroup GQ) (ℓ : ℕ) where
  W : Subgroup GQ
  τ : GQ
  φ : GQ
  conj : φ*τ*φ⁻¹*(τ^ℓ)⁻¹ ∈ W
  wild : ∀ H : Subgroup GQ, IsOpen (H : Set GQ) → ∀ w ∈ W, ∃ m : ℕ, w^(ℓ^m) ∈ H
  gen : ∀ H : Subgroup GQ, IsOpen (H : Set GQ) → W ≤ H → τ ∈ H → J ≤ H

namespace Tame
variable {J : Subgroup GQ} (U : Tame J ℓ)

theorem kills (hp : ∀ z : κ, z^ℓ = 1 → z = 1) (f : GQ →* κ)
    (hf : IsOpen (f.ker : Set GQ)) : U.W ≤ f.ker := by
  intro w hw
  obtain ⟨m,hm⟩ := U.wild _ hf w hw
  rw [MonoidHom.mem_ker,map_pow] at hm
  rw [MonoidHom.mem_ker]
  induction m with
  | zero => simpa using hm
  | succ m ih =>
    rw [pow_succ,pow_mul] at hm
    exact ih (hp _ hm)

theorem frob (hp : ∀ z : κ, z^ℓ = 1 → z = 1) (f : GQ →* κ)
    (hf : IsOpen (f.ker : Set GQ)) : (f U.τ)^ℓ = f U.τ := by
  have h := U.kills hp f hf U.conj
  simp only [MonoidHom.mem_ker,map_mul,map_inv,map_pow,mul_inv_eq_one] at h
  exact h.symm.trans (by rw [mul_comm (f _),mul_inv_cancel_right])

end Tame

def DigitsAt (τ : GQ) (ℓ B D : ℕ) (f χ : GQ →* κ) : Prop :=
  ∃ (h : ℕ) (z : κ) (d : ℕ → ℕ), 0 < h ∧ orderOf z = ℓ^h-1 ∧
    χ τ = z ^ stride ℓ h ∧ (f τ * χ τ ^ D)^B = z ^ readDigits ℓ h d ∧
    ∀ i < h, d i ≤ 2*(B*D)

theorem power {I : ℕ → Subgroup GQ} (hℓ : ℓ.Prime)
    (hp : ∀ z : κ, z^ℓ = 1 → z = 1) (hu : UnramifiedTrivial I κ)
    (U : Tame (I ℓ) ℓ) (f χ : GQ →* κ) (hf : IsOpen (f.ker : Set GQ))
    (hc : IsOpen (χ.ker : Set GQ))
    (ha : ∀ p : ℕ, p.Prime → p ≠ ℓ → ∀ σ ∈ I p, f σ ^ B = 1)
    (hn : ∀ p : ℕ, p.Prime → p ≠ ℓ → I p ≤ χ.ker)
    (hd : DigitsAt U.τ ℓ B D f χ) :
    ∃ c : ℤ, c.natAbs ≤ B*D ∧ ∀ σ, f σ ^ B = χ σ ^ c := by
  obtain ⟨_,_,_,hh,hz,hb,he,hd⟩ := hd
  obtain ⟨c,ht,hτ⟩ := bounded_digit hℓ.one_lt hh hz (U.frob hp f hf) hb he hd
  let ψ := f^B / χ^c
  have hs : IsOpen (ψ.ker : Set GQ) := by
    refine Subgroup.isOpen_mono (H₁ := f.ker ⊓ χ.ker) ?_ (hf.inter hc)
    intro σ hσ
    obtain ⟨h₁,h₂⟩ := Subgroup.mem_inf.mp hσ
    rw [MonoidHom.mem_ker] at h₁ h₂
    simp [MonoidHom.mem_ker,ψ,h₁,h₂]
  have hu' : ∀ p : ℕ, p.Prime → I p ≤ ψ.ker := by
    intro p hpr
    by_cases h : p = ℓ
    · subst p
      apply U.gen _ hs (U.kills hp ψ hs)
      simp only [MonoidHom.mem_ker,ψ,MonoidHom.div_apply,MonoidHom.pow_apply,
        MonoidHom.zpow_apply,div_eq_one,hτ]
    intro σ hσ
    have hχ := MonoidHom.mem_ker.mp (hn p hpr h hσ)
    simp [MonoidHom.mem_ker,ψ,ha p hpr h σ hσ,hχ]
  refine ⟨c,ht,fun σ => ?_⟩
  simpa only [ψ,MonoidHom.div_apply,MonoidHom.pow_apply,MonoidHom.zpow_apply,div_eq_one]
    using hu ψ hs hu' σ

end Adelic
