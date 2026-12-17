module

public import OnoSums.Sums

@[expose] public section
noncomputable section
namespace OnoSums

open Finset
open scoped ComplexConjugate

/-- A surjective map of finite groups preserves averages, by double counting. -/
theorem equal_fibers {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]
    (f : G →* H) (hf : Function.Surjective f) (v : H → ℝ) :
    (Fintype.card H : ℝ) * ∑ x, v (f x) = (Fintype.card G : ℝ) * ∑ y, v y := by
  have key (y : H) : ∑ x, v (y * f x) = ∑ x, v (f x) := by
    obtain ⟨a,rfl⟩ := hf y
    simpa [Function.comp_def] using Equiv.sum_comp (Equiv.mulLeft a) (v ∘ f)
  have key' (x : G) : ∑ y, v (y * f x) = ∑ y, v y :=
    Equiv.sum_comp (Equiv.mulRight (f x)) v
  have eq := Finset.sum_comm (s := (univ : Finset H)) (t := (univ : Finset G))
    (f := fun y x => v (y * f x))
  simpa only [key,key',Finset.sum_const,card_univ,nsmul_eq_mul] using eq

theorem phi_bound (N j : ℕ) : (N*j).totient ≤ j * N.totient := by
  induction j using Nat.recOnMul generalizing N with
  | zero => simp
  | one => simp
  | prime p hp =>
    rw [Nat.mul_comm N]
    by_cases hd : p ∣ N
    · exact (Nat.totient_mul_of_dvd hd).le
    rw [Nat.totient_mul_of_prime_of_not_dvd hp hd]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  | mul a b ha hb =>
    rw [← Nat.mul_assoc]
    calc
      _ ≤ b * (N*a).totient := hb _
      _ ≤ b * (a*N.totient) := Nat.mul_le_mul_left _ (ha _)
      _ = _ := by ring

theorem trivial_bound (s : Sign) (m n : ℕ) {c : ℕ} (hc : 0 < c) :
    |kloosterman s m n c| ≤ (c.totient : ℝ) := by
  let : NeZero c := ⟨hc.ne'⟩
  rw [kloosterman,dite_eq_left hc]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have per (u : (ZMod c)ˣ) : |(ZMod.stdAddChar (phase s m n u)).re| ≤ 1 := by
    apply (Complex.abs_re_le_norm _).trans
    rw [ZMod.stdAddChar_apply,Circle.norm_coe]
  simpa [ZMod.card_units_eq_totient] using
    (sum_le_sum (s := univ) fun u _ => per u)

theorem real_sum (s : Sign) (m n : ℕ) {c : ℕ} [NeZero c] :
    (kloosterman s m n c : ℂ) = ∑ u : (ZMod c)ˣ, ZMod.stdAddChar (phase s m n u) := by
  let v := fun u : (ZMod c)ˣ => ZMod.stdAddChar (phase s m n u)
  have h (u : (ZMod c)ˣ) : conj (v u) = v (-u) := by
    unfold v
    rw [← AddChar.map_neg_eq_conj]
    congr 1
    simp [phase,add_comm]
  have key : conj (∑ u, v u) = ∑ u, v u := by
    rw [map_sum]
    simp_rw [h]
    exact Equiv.sum_comp (Equiv.neg _) v
  rw [kloosterman,dite_eq_left (NeZero.pos c)]
  change ((∑ u, (v u).re : ℝ) : ℂ) = ∑ u, v u
  rw [← Complex.re_sum]
  apply Complex.ext
  · simp
  · have := congrArg Complex.im key
    simp only [Complex.conj_im] at this
    rw [Complex.ofReal_im]
    linarith

end OnoSums
