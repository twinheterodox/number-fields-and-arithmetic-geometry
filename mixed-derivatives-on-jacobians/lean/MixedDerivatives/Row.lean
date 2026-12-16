module

public import MixedDerivatives.RationalForm

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset


variable {K : Type*} [Field K] {p N g a b r : ℕ} [CharP K p]
    {x z : Fin g → K}

def singleForm (x z : Fin g → K) (r : ℕ) (E : Derivation ℤ K K) :=
  traceForm x z r (E ∘ x)

theorem Chart.rows (c : Chart N x z) (hp : p.Prime) (ho : Odd p) (hn : N < p)
    (P Q : Derivation ℤ K K) (hP : dual N a x z P) (hQ : dual N b x z Q)
    (ha : 1 ≤ a) (ha' : 2*a < N) (hb : 1 ≤ b) (hb' : 2*b < N) (e : b ≡ p*a [MOD N])
    (hr : N < 2*r) (hr' : r < N) (e' : r ≡ p*b [MOD N])
    (j : ℕ) (hj : j < p) :
    let H := ZMod.castHom (dvd_refl p) K (coeff p N b a)
    let B := ZMod.castHom (dvd_refl p) K (coeff p N r b)
    let f := singleForm x z r Q
    let g' := singleForm x z r P
    P^[p*j] (Q^[p-1-j] f) = -(H^j * B) ∧
      P^[p*j+p-1] (Q^[p-1-j] g') = -(H^(j+1) * B) := by
  let : Fact p.Prime := ⟨hp⟩
  let H := ZMod.castHom (dvd_refl p) K (coeff p N b a)
  let B := ZMod.castHom (dvd_refl p) K (coeff p N r b)
  have h := c.short hp ho hn P Q hP hQ hb' e
  have hH : H ≠ 0 := (map_ne_zero_iff _ (RingHom.injective _)).mpr
    (coeff_unit _ _ _ _ hp hn (by omega) ha ha' e)
  have hc : Q H = 0 := prime_constant _ _
  have hf : Q^[p-1] (singleForm x z r Q) = -B := by
    have hh := trace_cartier hp ho Q x z c.curve hn ⟨g,c.size⟩ (by omega : 1 ≤ r) hr' hQ
    have h0 : Q^[p] ∘ x = fun _ => 0 := by
      funext i
      rw [Function.comp_apply, ← iterDer_apply hp, c.last hp ho hn Q hQ hr hr' e']
      rfl
    rw [h0, show traceForm x z r (fun _ => 0) = 0 by simp [traceForm],zero_sub] at hh
    unfold singleForm B
    rw [← hh,neg_neg]
  have hg : P^[p-1] (singleForm x z r P) = H * singleForm x z r Q := by
    have hh := trace_cartier hp ho P x z c.curve hn ⟨g,c.size⟩ (by omega : 1 ≤ r) hr' hP
    have he : P^[p] ∘ x = fun i => H * Q (x i) := by
      funext i
      rw [Function.comp_apply, ← iterDer_apply hp, h]
      rfl
    rw [he, coeff_distinct (by omega) hr' e (by omega), map_zero,sub_eq_zero] at hh
    unfold singleForm
    rw [← hh]
    simp only [traceForm,mul_sum,Function.comp_apply]
    apply sum_congr rfl
    intro i _
    ring
  have hcomm : Function.Commute (P : K → K) Q := by
    intro w
    apply mul_left_cancel₀ hH
    have he (u : K) : H * Q u = P^[p] u := by rw [← iterDer_apply hp,h]; rfl
    rw [← show P (H * Q w) = H * P (Q w) by
      rw [Derivation.leibniz, show P H = 0 from prime_constant _ _]; simp, he, he]
    exact Function.iterate_succ_apply' (P : K → K) p w |>.symm.trans
      (Function.iterate_succ_apply (P : K → K) p w)
  have aux (u : K) : P^[p*j] (Q^[p-1-j] u) = H^j * Q^[p-1] u := by
    rw [multiple_power hp P Q H hc h,← Function.iterate_add_apply,
      Nat.add_sub_of_le (by omega : j ≤ p-1)]
  dsimp only
  constructor
  · rw [aux,hf,mul_neg]
  · rw [show p*j+p-1=p*j+(p-1) by have := hp.pos; omega,Function.iterate_add_apply,
        hcomm.iterate_iterate (p-1) (p-1-j) _,hg,const_rule Q hc,
        const_rule P (show P H = 0 from prime_constant _ _),aux,hf]
    change H * (H^j * -B) = -(H^(j+1) * B)
    ring

end MixedDerivatives
