module

public import MockCoefficients.ShiftPull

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
variable {L m : ℕ} [NeZero L] [NeZero m]

theorem shift_weak (hf : Essential L k f) (a : ℚ)
    (hi : Modular.InvAt k (Gamma1 N) (f ∘ move one_pos a))
    (hh : MDiff (f ∘ move one_pos a)) :
    Essential N k (f ∘ move one_pos a) := by
  have h₂ := hi.mono (Modular.gamma_le_gamma1 _)
  suffices ∀ γ : SL(2, ℤ), Expands N ((f ∘ move one_pos a) ∣[k] γ) ∧
      rows N ((f ∘ move one_pos a) ∣[k] γ) 0 = 0 from
    ⟨⟨h₂,hh,fun γ => (this γ).1⟩,hi,fun γ => (this γ).2⟩
  intro γ
  obtain ⟨g,u,v,t,hu,_,ha⟩ := slash_affine k γ one_pos a
  have he : (f ∘ move one_pos a) ∣[k] γ =
      (t:ℂ)^(-k) • ((f ∣[k] g⁻¹) ∘ move hu v) := funext (ha f)
  have : NeZero u.den := ⟨u.den_ne_zero⟩
  have hs : Slow ((f ∘ move one_pos a) ∣[k] γ) := by
    rw [he]
    exact ((move_expansion (hf.weak.expansions g⁻¹) hu v).expands.smul _).slow
  have hw := hs.expands (period_of_gamma (h₂.slash_SL γ)) (hh.slash k γ)
  refine ⟨hw,?_⟩
  rw [he] at hw ⊢
  exact move_zero (hf.weak.expansions g⁻¹) hu v (hf.constant _) hw

theorem shift_move (a : ℚ) (k : ℤ) (f : ℍ → ℂ) :
    f ∣[k] Modular.Umat a = f ∘ move one_pos a := by
  funext z
  rw [Modular.slash_U,Function.comp_apply]
  congr 1
  apply UpperHalfPlane.ext
  rw [Modular.smul_U]
  simp [move,affine]

theorem shift_restrict (a : ℚ) (f : ℍ → ℂ) :
    restrictH (fun z => (f ∘ ofComplex) (z+a)) = f ∘ move one_pos a := by
  funext z
  change f (ofComplex ((z:ℂ)+a)) = f _
  rw [show (z:ℂ)+a = (move one_pos a z : ℂ) by simp [move,affine],ofComplex_apply]

theorem shift_essential (hf : Essential L k f) (hn : L*m^2 ∣ N) (b : ZMod m) :
    Essential N k (f ∣[k] Modular.Umat (b.val/m)) := by
  rw [shift_move]
  apply shift_weak hf
  · intro γ hγ
    obtain ⟨g,hg,he⟩ := shift_lift (NeZero.pos m) b.val hn hγ
    rw [Int.cast_natCast] at he
    rw [he.slash,hf.fixed g hg]
  rw [← shift_restrict]
  apply restrict_holo
  intro z hz
  let a : ℚ := (b.val:ℚ)/m
  have he : DifferentiableAt ℂ (fun x : ℂ => x + (a:ℂ)) z := differentiableAt_id.add_const _
  have hw := (lift_holo hf.weak.holo _ (rational_shift_upper a z hz)).comp z he
  exact hw

theorem shift_algebraic (hf : Essential L k f) (hn : L*m^2 ∣ N)
    (ha : ∀ i, rows L f i ∈ algs) (b : ZMod m) (i : ℤ) :
    rows N (f ∣[k] Modular.Umat (b.val/m)) i ∈ algs := by
  have h := (shift_essential hf hn b).weak.expands
  rw [shift_move] at h ⊢
  exact move_algebraic hf.weak.expands one_pos _ ha h i
end Arithmetic
end MockCoefficients
