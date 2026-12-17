module

public import MockCoefficients.MoveExpansion

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Arithmetic

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open UpperHalfPlane ModularForm CongruenceSubgroup MatrixGroups LaurentSeries
open scoped Classical ModularForm Modular Manifold
open Arcs
variable {N : ℕ} [NeZero N] {k : ℤ} {f g : ℍ → ℂ}

open Jet Coordinates
variable {L d : ℕ}

def oldFunction (hd : 0 < d) (f : ℍ → ℂ) :=
  f ∘ move (a := d) (by exact_mod_cast hd) 0

theorem oldFunction_eq (hd : 0 < d) (f : ℍ → ℂ) :
    oldFunction hd f = restrictH (dilate d (f ∘ ofComplex)) := by
  rw [dilate_move hd,extension_restrict]
  rfl

theorem oldFunction_fixed (hd : 0 < d) (hn : L*d ∣ N) (hf : Modular.InvAt k (Gamma1 L) f) :
    Modular.InvAt k (Gamma1 N) (oldFunction hd f) := by
  have hL := Nat.pos_of_mul_pos_right (Nat.pos_of_dvd_of_pos hn (NeZero.pos N))
  have he : oldFunction hd f = ((d:ℂ)^(k-1))⁻¹ • (f ∣[k] Modular.Vmat d) := by
    funext z
    have hz : move (a := d) (by exact_mod_cast hd) 0 z = Modular.toReal (Modular.Vmat d) • z := by
      apply UpperHalfPlane.ext
      rw [Modular.smul_V hd]
      simp [move,affine]
    rw [oldFunction,Function.comp_apply,hz,Pi.smul_apply,smul_eq_mul,Modular.slash_V hd,
      mul_comm _ ((d:ℂ)^_),inv_mul_cancel_left₀ (zpow_ne_zero _ (by exact_mod_cast hd.ne'))]
  rw [he]
  exact ((hf.slash_V hL hd).mono (Modular.gamma1_le hn)).smul _

theorem oldFunction_holo (hd : 0 < d) (hf : MDiff f) : MDiff (oldFunction hd f) := by
  rw [oldFunction_eq]
  apply restrict_holo
  intro u hu
  exact (lift_holo hf _ (dilate_upper hd hu)).comp u
    (differentiableAt_const _ |>.mul differentiableAt_id)

variable [NeZero L]

theorem Essential.old (hf : Essential L k f) (hd : 0 < d) (hn : L*d ∣ N) :
    Essential N k (oldFunction hd f) := by
  have h₁ := oldFunction_fixed hd hn hf.fixed
  have h₂ := h₁.mono (Modular.gamma_le_gamma1 _)
  have h₃ := oldFunction_holo hd hf.weak.holo
  suffices ∀ γ : SL(2, ℤ), Expands N (oldFunction hd f ∣[k] γ) ∧
      rows N (oldFunction hd f ∣[k] γ) 0 = 0 from
    ⟨⟨h₂,h₃,fun γ => (this γ).1⟩,h₁,fun γ => (this γ).2⟩
  intro γ
  obtain ⟨g,u,v,t,hu,_,ha⟩ := slash_affine k γ (a := d) (by exact_mod_cast hd) 0
  have he : oldFunction hd f ∣[k] γ =
      (t:ℂ)^(-k) • ((f ∣[k] g⁻¹) ∘ move hu v) := funext (ha f)
  have : NeZero u.den := ⟨u.den_ne_zero⟩
  have hs : Slow (oldFunction hd f ∣[k] γ) := by
    rw [he]
    exact ((move_expansion (hf.weak.expansions g⁻¹) hu v).expands.smul _).slow
  have hw := hs.expands (period_of_gamma (h₂.slash_SL γ)) (h₃.slash k γ)
  refine ⟨hw,?_⟩
  rw [he] at hw ⊢
  exact move_zero (hf.weak.expansions g⁻¹) hu v (hf.constant _) hw

theorem Essential.old_alg (hf : Essential L k f) (hd : 0 < d) (hn : L*d ∣ N)
    (h : ∀ n, rows L f n ∈ algs) (i : ℤ) :
    rows N (oldFunction hd f) i ∈ algs :=
  move_algebraic hf.weak.expands (a := d) (by exact_mod_cast hd) 0 h
    (hf.old hd hn).weak.expands i
end Arithmetic
end MockCoefficients
