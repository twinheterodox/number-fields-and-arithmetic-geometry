module

public import MixedDerivatives.Tower

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset


variable {K : Type*} [Field K]

def represents (D : Derivation ℤ K K) (n : ℕ) (F u : K) (a : Fin n → K) : Prop :=
  (∀ i, D (a i) = 0) ∧ u = ∑ i : Fin n, a i * D^[i.val] F

theorem represents_step (D : Derivation ℤ K K) (n : ℕ) (F u : K) (a : Fin (n+1) → K) :
    represents D (n+1) F u a ↔
      D (a 0) = 0 ∧ represents D n (D F) (u-a 0*F) (fun i => a i.succ) := by
  unfold represents
  rw [Fin.sum_univ_succ,Fin.forall_fin_succ]
  simp only [Fin.val_zero, Function.iterate_zero_apply, Fin.val_succ,
    Function.iterate_succ_apply, and_assoc]
  rw [sub_eq_iff_eq_add',add_comm (a 0 * F)]

theorem represents_killed (D : Derivation ℤ K K) (n : ℕ) (F u : K) (a : Fin n → K)
    (ha : represents D n F u a) (h : D^[n] F = 0) : D^[n] u = 0 := by
  rw [ha.2,derivative_sum]
  apply sum_eq_zero
  intro i _
  rw [const_rule D (ha.1 i),← Function.iterate_add_apply,add_comm,
    Function.iterate_add_apply,h,Function.iterate_fixed (map_zero D),mul_zero]

theorem represents_unique (D : Derivation ℤ K K) (n : ℕ) (F : K)
    (h : D^[n] F = 0) (ht : 0 < n → D^[n-1] F ≠ 0)
    (u : K) (hu : D^[n] u = 0) : ∃! a, represents D n F u a := by
  induction n generalizing F u with
  | zero =>
    refine ⟨0, ?_,fun _ _ => Subsingleton.elim ..⟩
    simpa [represents] using hu
  | succ n ih =>
    have hfn : D^[n] F ≠ 0 := ht (by omega)
    have he : D^[n] (D F) = 0 := h
    let c := D^[n] u / D^[n] F
    have hc : D c = 0 := by
      dsimp [c]
      rw [Derivation.leibniz_div,← Function.iterate_succ_apply' (D : K → K) n F,
        ← Function.iterate_succ_apply' (D : K → K) n u, h, hu]
      simp
    have hs (w : K) (hw : D w = 0) : D^[n] (u-w*F) = 0 ↔ w = c := by
      have hh := map_sub ((D.toLinearMap : Module.End ℤ K)^n) u (w*F)
      simp only [pow_apply_eq_iterate] at hh
      have h₁ : D^[n] (u-w*F) = D^[n] u - D^[n] (w*F) := hh
      rw [h₁,const_rule D hw,sub_eq_zero,eq_comm,← eq_div_iff hfn]
    have hgt : 0 < n → D^[n-1] (D F) ≠ 0 := by
      intro hn
      rw [← Function.iterate_succ_apply, show (n-1).succ = n by omega]
      exact hfn
    obtain ⟨b,hb,hub⟩ := ih (D F) he hgt (u-c*F) ((hs c hc).mpr rfl)
    refine ⟨Fin.cons c b,?_,?_⟩
    · dsimp only
      rw [represents_step]
      simpa only [Fin.cons_zero, Fin.cons_succ] using And.intro hc hb
    intro a ha
    rw [represents_step] at ha
    have h₀ := (hs _ ha.1).mp (represents_killed _ _ _ _ _ ha.2 he)
    have h₁ := ha.2
    rw [h₀] at h₁
    have h₂ := hub _ h₁
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using h₀
    · simpa only [Fin.cons_succ] using congrFun h₂ j


theorem Tower.basis_criterion {p N g l : ℕ} [CharP K p] {x z : Fin g → K}
    {s : ℕ → ℕ} {E : ℕ → Derivation ℤ K K} (t : Tower p N l x z s E)
    (d : ℕ → K) (hd : ∀ i ≤ l, ∀ j, E i (d j) = 0) (v : K) :
    let F := contraction N x z d v (E 0)
    ((E 0)^[p^(l+1)-1] F = 0 ↔ d (s (l+1)) = 0) ∧
      (d (s (l+1)) ≠ 0 → ∀ u : K, ∃! a, represents (E 0) (p^(l+1)) F u a) := by
  intro F
  have ht : (E 0)^[p^(l+1)-1] F = 0 ↔ d (s (l+1)) = 0 := by
    have hh := t.top d hd v 0 (Nat.zero_le l)
    rw [Nat.sub_zero] at hh
    have hu : ∏ j ∈ Ico 0 (l+1), hwt K p N s j ≠ 0 :=
      prod_ne_zero_iff.mpr fun j hj => t.unit (Nat.le_of_lt_succ (mem_Ico.mp hj).2)
    rw [hh,mul_eq_zero, neg_eq_zero, or_iff_left hu]
  have hz (u : K) : (E 0)^[p^(l+1)] u = 0 := t.nil 0 (Nat.zero_le l) u
  exact ⟨ht,fun h u => represents_unique _ _ F (hz F) (fun _ => ht.not.mpr h) u (hz u)⟩

end MixedDerivatives
