module

public import MixedDerivatives.Doubling

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset

open Jet
variable {R K : Type} [CommRing R] [Field K] {p N l g : ℕ}
    {r : Reduction R K p} {x z : Fin g → R} {s : ℕ → ℕ} {F : Fields R}

variable [CharP K p]
open scoped IsMulCommutative

variable {O L : Type} [CommRing O] [Field L] [CharP L p]
    [IsDomain R] [CharZero R] [Field.FG K]

theorem Divisor.product_law [IsDomain O] [CharZero O]
    (c : Divisor (2^(l+2)-1) r x z) (hp : p.Prime) (hl : 1 ≤ l)
    (hn : 2^(l+2)-1 < p) (he : p ≡ 2 [MOD 2^(l+2)-1])
    (hd : ∀ i ≤ l, dualAt (2^(l+2)-1) (2^i) x z (F.field i))
    (t : Mark p F O) (q : Reduction O L p) (hr : ∀ j, x j ∈ t.regular) (k : ℕ → ℕ) :
    let n := 2^(l+2)-1
    let b := cost p (range (l+1)) k
    let a := t.atPoint (corner p l F k (∏ j, x j))
    Exact p b a ∧ ∃ y : O, a = (p:O)^b * y ∧
      q.map y = -(startUnit p n l powers : L) *
        ((orbitUnit p n l powers).val : L)^(∑ i ∈ range (l+1), k i) := by
  have m := c.model (doubling_shape hp hl hn he) (F:=F) hd
  have hg : g+1 = 2^(l+1) := by
    have h := m.size
    rw [pow_succ' 2 (l+1)] at h
    omega
  have hpole : powers (l+1) = g+1 := hg.symm
  have hg0 : 0 < g := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ l+1 by omega)
    omega
  have h1 : (-1:R)^(g+1) = 1 := by
    rw [hg,pow_succ',pow_mul]
    simp
  have hprod : integralForm (2^(l+2)-1) x z (basisVec (g+1)) 0 (F.field 0) =
      ∏ j, x j := by
    rw [basisForm _ _ (by omega) (by have := c.size;omega),
      integral_product x z (F.field 0) c.size hg0 (by simpa using hd 0 (by omega)),h1,one_mul]
  have hreg : integralForm (2^(l+2)-1) x z (basisVec (g+1)) 0 (F.field 0) ∈ t.regular := by
    rw [hprod]
    exact t.regular.prod_mem (fun j _ => hr j)
  have hh : (basisVec (g+1) (powers (l+1)) : R) = 1 := by simp [basisVec,hpole]
  have hc : (basisVec (g+1) (powers (l+1)) : R) ∈ t.regular := hh.symm ▸ t.regular.one_mem
  obtain ⟨y,hy,hz⟩ := m.at_mark t q (basisVec (g+1)) (fun _ _ => basis_constant _ (g+1))
    0 hreg hc k
  have hu : t.atPoint (1:R) = 1 := by simpa using t.at_nat 1
  rw [hprod] at hy
  rw [hh,hu,map_one,neg_mul,one_mul] at hz
  refine ⟨?_,y,hy,hz⟩
  rw [hy,value p _ q.map (Nat.cast_ne_zero.mpr hp.ne_zero) q.kernel,hz]
  simp [(m.units L).1,(m.units L).2]
end MixedDerivatives
