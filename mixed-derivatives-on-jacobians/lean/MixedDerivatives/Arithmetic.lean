module

public import MixedDerivatives.FiniteBase

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset

open Jet
variable {R K : Type} [CommRing R] [Field K] {p N l g : ℕ}
    {r : Reduction R K p} {x z : Fin g → R} {s : ℕ → ℕ} {F : Fields R}

variable {O : Type} [CommRing O] {y : Fin g → R}

variable {L : Type} [Field L] [CharP L p] [CharP K p] [IsDomain R] [CharZero R]
    [IsDomain O] [CharZero O]

theorem Germ.orbit_formula (t : Germ p N x y O) (h : Shape p N l s)
    (r : Reduction R K p) (q : Reduction O L p)
    (hs : N = 2*g+1) (hu : ∀ a : ℕ, ¬p ∣ a → IsUnit (a:R))
    (hz : ∀ i, z i*y i = 1) (hfinite : (t.B.map r.map : Set K).Finite)
    (D : ℕ → Derivation ℤ R R) (hd : ∀ i ≤ l, dualAt N (s i) x z (D i))
    (hc : ∀ i ≤ l, ∀ u ∈ t.B, D i u = 0)
    (d : ℕ → R) (hd' : ∀ j, d j ∈ t.B) (v : R)
    (hr : integralForm N x z d v (D 0) ∈ t.U) (k : ℕ → ℕ) :
    let n := shifts p l (fun _ => p-1) k
    let b := cost p (range (l+1)) k
    let u := t.specialize (sequence D n (l+1) (integralForm N x z d v (D 0)))
    let w := ((orbitUnit p N l s).val:L)
    w ≠ 0 ∧ (startUnit p N l s:L) ≠ 0 ∧
    (Exact p b u ↔ ¬(p:O) ∣ t.specialize (d (s (l+1)))) ∧
    ∃ a : O, u = (p:O)^b*a ∧
      q.map a = -q.map (t.specialize (d (s (l+1)))) * (startUnit p N l s:L) *
        w^(∑ i ∈ range (l+1), k i) := by
  have : Field.FG K := t.fg r h.prime hfinite
  have hb := t.roots r h.prime hfinite
  obtain ⟨F,T,hF,hT,hT'⟩ := t.make_fields hs h.prime hz D hd hc
  have c := t.divisor r h.prime hs hu hz hb
  have m := c.model (F:=F) h (fun i hi => by rw [hF i hi]; exact hd i hi)
  have hcd (i : ℕ) (hi : i ≤ l) (j : ℕ) : F.field i (d j) = 0 := by
    rw [hF i hi];exact hc i hi _ (hd' j)
  have hg : integralForm N x z d v (F.field 0) ∈ T.regular := by
    rw [hT,hF 0 (by omega)];exact hr
  have htr : d (s (l+1)) ∈ T.regular := by rw [hT];exact t.base (hd' _)
  have hi := m.exact_mark T q d hcd v hg htr k
  have hj := m.at_mark T q d hcd v hg htr k
  have hf := sequence_eq F.field D (shifts p l (fun _ => p-1) k) (l+1)
    (fun i hi => hF i (by omega))
  rw [corner,act_sequence,hf,hF 0 (by omega),hT'] at hi hj
  exact ⟨(m.units L).2,(m.units L).1,hi,hj⟩

theorem Germ.doubling_formula (t : Germ p (2^(l+2)-1) x y O)
    (hp : p.Prime) (hl : 1 ≤ l) (hn : 2^(l+2)-1 < p) (he : p ≡ 2 [MOD 2^(l+2)-1])
    (r : Reduction R K p) (q : Reduction O L p)
    (hs : 2^(l+2)-1 = 2*g+1) (hu : ∀ a : ℕ, ¬p ∣ a → IsUnit (a:R))
    (hz : ∀ i, z i*y i = 1) (hfinite : (t.B.map r.map : Set K).Finite)
    (D : ℕ → Derivation ℤ R R) (hd : ∀ i ≤ l, dualAt (2^(l+2)-1) (2^i) x z (D i))
    (hc : ∀ i ≤ l, ∀ u ∈ t.B, D i u = 0)
    (k : ℕ → ℕ) :
    let N := 2^(l+2)-1
    let n := shifts p l (fun _ => p-1) k
    let b := cost p (range (l+1)) k
    let u := t.specialize (sequence D n (l+1) (∏ j, x j))
    Exact p b u ∧ ∃ a : O, u = (p:O)^b*a ∧ q.map a = -(startUnit p N l powers:L) *
       ((orbitUnit p N l powers).val:L)^(∑ i ∈ range (l+1), k i) := by
  have : Field.FG K := t.fg r hp hfinite
  have hb := t.roots r hp hfinite
  obtain ⟨F,T,hF,hT,hT'⟩ := t.make_fields (s:=powers) hs hp hz D hd hc
  have c := t.divisor r hp hs hu hz hb
  have hj := c.product_law (F:=F) hp hl hn he
    (fun i hi => by rw [hF i hi];exact hd i hi) T q
    (fun j => by rw [hT];exact t.abscissas j) k
  have hf := sequence_eq F.field D (shifts p l (fun _ => p-1) k) (l+1)
    (fun i hi => hF i (by omega))
  dsimp only at hj
  rw [corner,act_sequence,hf,hT'] at hj
  exact hj
end MixedDerivatives
