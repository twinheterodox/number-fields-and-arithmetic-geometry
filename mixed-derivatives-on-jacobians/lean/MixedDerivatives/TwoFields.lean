module

public import MixedDerivatives.Arithmetic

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

variable {a b : ℕ} {P Q : Derivation ℤ R R}

omit [IsDomain O] [CharZero O] in
theorem Germ.seven_fields (t : Germ p 7 x y O) (hp : p.Prime) (h : 7 < p)
    (he : (p ≡ 2 [MOD 7] ∧ a=1 ∧ b=2) ∨ (p ≡ 4 [MOD 7] ∧ a=2 ∧ b=1))
    (r : Reduction R K p) (hs : 7 = 2*g+1)
    (hu : ∀ n : ℕ, ¬p ∣ n → IsUnit (n:R))
    (hz : ∀ i, z i*y i = 1) (hfinite : (t.B.map r.map : Set K).Finite)
    (hP : dualAt 7 a x z P) (hQ : dualAt 7 b x z Q)
    (hp₀ : ∀ u ∈ t.B, P u = 0) (hq₀ : ∀ u ∈ t.B, Q u = 0) :
    ∃ F : Fields R, ∃ T : Mark p F O, Model 7 1 r x z (seven a b) F ∧
      F.field 0 = P ∧ F.field 1 = Q ∧ T.regular = t.U ∧ T.atPoint = t.specialize := by
  have hb := t.roots r hp hfinite
  let D := fun i : ℕ => if i=0 then P else Q
  have hd (i : ℕ) (hi : i ≤ 1) : dualAt 7 (seven a b i) x z (D i) := by
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact hP
    · exact hQ
  have hc (i : ℕ) (_ : i ≤ 1) : ∀ u ∈ t.B, D i u = 0 := by
    unfold D
    split <;> assumption
  obtain ⟨F,T,hF,hT,hT'⟩ := t.make_fields hs hp hz D hd hc
  have m := (t.divisor r hp hs hu hz hb).model (F:=F) (seven_shape hp h he)
    (fun i hi => by rw [hF i hi];exact hd i hi)
  exact ⟨F,T,m,hF 0 (by decide),hF 1 le_rfl,hT,hT'⟩

def primitive (p j : ℕ) (x z : Fin g → R) (P Q : Derivation ℤ R R) :=
  if j=0 then Q^[p-1] (traceForm x z 4 (Q ∘ x))
  else P^[p*j-1] (Q^[p-j] (traceForm x z 4 (P ∘ x)))

omit [IsDomain O] [CharZero O] in
theorem Germ.seven_row (t : Germ p 7 x y O) (hp : p.Prime) (h : 7 < p)
    (he : (p ≡ 2 [MOD 7] ∧ a=1 ∧ b=2) ∨ (p ≡ 4 [MOD 7] ∧ a=2 ∧ b=1))
    (r : Reduction R K p) (hs : 7 = 2*g+1)
    (hu : ∀ n : ℕ, ¬p ∣ n → IsUnit (n:R))
    (hz : ∀ i, z i*y i = 1) (hfinite : (t.B.map r.map : Set K).Finite)
    (hP : dualAt 7 a x z P) (hQ : dualAt 7 b x z Q)
    (hp₀ : ∀ u ∈ t.B, P u = 0) (hq₀ : ∀ u ∈ t.B, Q u = 0)
    (q : Reduction O L p) (j : ℕ) (hj : j ≤ p) :
    let v := t.specialize (primitive p j x z P Q)
    q.map v = -(rowScale p 7 (seven a b) j : L) ∧ ¬(p:O) ∣ v ∧
      multiplicity p ((p*j).factorial * (p-j).factorial) =
        if j = 0 then 1 else if j = p then p+1 else j := by
  obtain ⟨F,T,m,hP',hQ',hT,hv⟩ := t.seven_fields hp h he r hs hu hz hfinite hP hQ hp₀ hq₀
  have hf : component F x z (seven a b 2) 1 ∈ T.regular := by
    rw [component,hT,hQ']; exact t.component_regular Q hs hQ 4
  have hg : component F x z (seven a b 2) 0 ∈ T.regular := by
    rw [component,hT,hP']; exact t.component_regular P hs hP 4
  have hj' := m.primitive_row T q hf hg j hj
  simp only [hv,primitiveRow,component,mixedAt,hP',hQ',Function.iterate_zero_apply] at hj'
  have hk : q.map (t.specialize (primitive p j x z P Q)) =
      -(rowScale p 7 (seven a b) j:L) := hj'
  exact ⟨hk,by rw [← q.kernel,hk]; exact neg_ne_zero.mpr (m.toShape.row_units j L).1,
    row_denominator hp hj⟩

omit [IsDomain O] [CharZero O] [CharP L p] in
theorem Germ.seven_lattice (t : Germ p 7 x y O) (hp : p.Prime) (h : 7 < p)
    (he : (p ≡ 2 [MOD 7] ∧ a=1 ∧ b=2) ∨ (p ≡ 4 [MOD 7] ∧ a=2 ∧ b=1))
    (r : Reduction R K p) (hs : 7 = 2*g+1)
    (hu : ∀ n : ℕ, ¬p ∣ n → IsUnit (n:R))
    (hz : ∀ i, z i*y i = 1) (hfinite : (t.B.map r.map : Set K).Finite)
    (hP : dualAt 7 a x z P) (hQ : dualAt 7 b x z Q)
    (hp₀ : ∀ u ∈ t.B, P u = 0) (hq₀ : ∀ u ∈ t.B, Q u = 0)
    (q : Reduction O L p) (j k u : ℕ) (hj : 1 ≤ j) (hj' : j+2 ≤ p) :
    let n := p*j+k*(p^3-1)
    let m := p-j+u*(p^3-1)
    let b' := k*p+u*p^2
    let c := -(rowScale p 7 (seven a b) j:L)*(rowStep p 7 (seven a b):L)^(k+u)
    (∃ v : O, t.specialize (P^[n-1] (Q^[m] (traceForm x z 4 (P ∘ x)))) =
      (p:O)^b'*v ∧ q.map v = c) ∧
    (j+3 ≤ p → ∃ v : O, t.specialize (P^[n] (Q^[m-1] (traceForm x z 4 (Q ∘ x)))) =
      (p:O)^b'*v ∧ q.map v = c) := by
  have : Field.FG K := t.fg r hp hfinite
  obtain ⟨F,T,m,hP',hQ',hT,hv⟩ := t.seven_fields hp h he r hs hu hz hfinite hP hQ hp₀ hq₀
  have hf : component F x z (seven a b 2) 1 ∈ T.regular := by
    rw [component,hT,hQ']; exact t.component_regular Q hs hQ 4
  have hg : component F x z (seven a b 2) 0 ∈ T.regular := by
    rw [component,hT,hP']; exact t.component_regular P hs hP 4
  have hpj := Nat.le_mul_of_pos_right p hj
  dsimp only
  constructor
  · have hh := m.primitive_lattice T q hg j k u hj hj'
    simp only [hv,mixedAt,component,hP',hQ'] at hh
    rw [show p*j+k*(p^3-1)-1=p*j-1+k*(p^3-1) by omega]
    exact hh
  · intro hj''
    have hh := m.first_lattice T q hf j k u hj hj''
    simp only [hv,mixedAt,component,hP',hQ'] at hh
    rw [show p-j+u*(p^3-1)-1=p-1-j+u*(p^3-1) by omega]
    exact hh
end MixedDerivatives
