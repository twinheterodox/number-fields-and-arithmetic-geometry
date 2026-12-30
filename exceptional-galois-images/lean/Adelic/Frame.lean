module

public import Adelic.Integral

@[expose] public section
noncomputable section
namespace Adelic
open Finset

variable {k A W : Type} [Field k] [Group A] [Fintype A] [AddCommGroup W] [Module k W]

namespace Frame
variable (D : Frame k A W)

theorem avg_eval (x : W) :
    D.avg x = (Fintype.card A : k)⁻¹ • ∑ a : A, D.diag a x := by
  simp [avg,LinearMap.sum_apply]

theorem apply_P (x : W) : D.P x = (2 : k)⁻¹ • (D.avg x - D.z (D.avg x)) := rfl

theorem fixed (x : W) (a : A) : D.diag a (D.P x) = D.P x := by
  have ha : D.diag a (D.avg x) = D.avg x := by
    rw [D.avg_eval,map_smul,map_sum]
    congr 1
    exact (show ∑ b : A, D.diag a (D.diag b x) = ∑ b : A, D.diag (a*b) x by
      simp [mul_apply_eq_comp]).trans (Equiv.sum_comp (Equiv.mulLeft a) (fun b => D.diag b x))
  rw [D.apply_P,map_smul,map_sub,← D.commute,ha]

theorem odd (x : W) : D.z (D.P x) = - D.P x := by
  rw [D.apply_P,map_smul,map_sub,D.invol,← smul_neg,neg_sub]

/-- Galois may permute the diagonal summands. -/
theorem invariant (g : Module.End k W) (e : Equiv.Perm A)
    (h : ∀ a x, g (D.diag a x) = D.diag (e a) (g x))
    (hz : ∀ x, g (D.z x) = D.z (g x)) (x : W) : g (D.P x) = D.P (g x) := by
  have ha : g (D.avg x) = D.avg (g x) := by
    rw [D.avg_eval,D.avg_eval,map_smul,map_sum]
    simp_rw [h]
    rw [Equiv.sum_comp e (fun a => D.diag a (g x))]
  rw [D.apply_P,D.apply_P,map_smul,map_sub,hz,ha]

variable [CharZero k]

theorem retract {x : W} (ho : D.z x = -x) (hd : ∀ a, D.diag a x = x) : D.P x = x := by
  have ha : D.avg x = x := by
    rw [D.avg_eval]
    simp_rw [hd]
    rw [sum_const,card_univ,← Nat.cast_smul_eq_nsmul k,inv_smul_smul₀]
    exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [D.apply_P,ha,ho,sub_neg_eq_add,← two_smul k,inv_smul_smul₀ (by norm_num)]

theorem idempotent (x : W) : D.P (D.P x) = D.P x :=
  D.retract (D.odd x) (D.fixed x)

namespace OddBlock
variable {D} {V J : Type} [AddCommGroup V] [Module k V] (U : OddBlock D J V)

omit [Fintype A] [CharZero k] in
theorem faithful [Nontrivial V] : Function.Injective U.scalar := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  intro x y h
  ext i
  have he : x i • v = y i • v := LinearMap.congr_fun (congrFun (U.injective h) i) v
  exact smul_left_injective k hv he

theorem one_copy : LinearMap.range D.P = LinearMap.range U.scalar := by
  apply Submodule.ext; intro y
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨f,hf⟩ := (U.odd _).mp (D.odd x)
    have h (i : J) (a : A) (v : V) : U.act a (f i v) = f i (U.act a v) := by
      have he := D.fixed x a
      rw [← hf,U.transform] at he
      have hc := LinearMap.congr_fun (congrFun (U.injective he) i) (U.act a v)
      simpa using hc
    choose c hc using fun i => U.schur _ (h i)
    exact ⟨c,by rw [funext hc] at hf; exact hf⟩
  · rintro ⟨f,rfl⟩
    refine ⟨_,D.retract ((U.odd _).mpr ⟨_,rfl⟩) ?_⟩
    intro a
    change D.diag a (U.embed (fun i => f i • LinearMap.id)) = U.embed (fun i => f i • LinearMap.id)
    rw [U.transform]
    congr 1
    ext i v
    simp

end OddBlock
end Frame
end Adelic
