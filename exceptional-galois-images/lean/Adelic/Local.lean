module

public import Adelic.Discriminant
public import Adelic.Sections

@[expose] public section
noncomputable section
namespace Adelic
open Signed

def inertiaPower (e D : ℕ) := e * (2*D).factorial

theorem power_pos {e : ℕ} (he : 0 < e) (D : ℕ) : 0 < inertiaPower e D :=
  Nat.mul_pos he (Nat.factorial_pos _)

variable {e D ℓ : ℕ} {k : Type} [Field k]

/-- Reduction of an inertia eigenvalue on restricting to the fixed
Galois field of degree e. A local integral ring is needed here. -/
def Reduced (D : ℕ) (y : kˣ) : Prop :=
  ∃ (O : Type) (_ : CommRing O) (ι : O →+* Qbar) (r : O →+* k) (x : O),
    Function.Injective ι ∧ Generated D (ι x) ∧ r x = (y : k)

theorem Reduced.kill {y : kˣ} (h : Reduced D (y^e)) : y^(inertiaPower e D) = 1 := by
  obtain ⟨_,_,ι,r,x,hi,hx,hy⟩ := h
  have h' : x^(2*D).factorial = 1 := hi (by rw [map_pow,hx.killed,map_one])
  rw [inertiaPower,pow_mul]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,← hy,← map_pow,h',map_one,Units.val_one]

/-- Finite inertial type, as opposed to actual inertia on the
coefficient-adic representation. The diagonal description is over
characteristic zero for each finite-order operator separately. -/
structure FiniteType (J : Subgroup GQ) (D : ℕ) where
  V : Type
  [group : Group V]
  act : J →* V
  diagonal : ∀ g : J, ∃ (n : ℕ) (a : Fin n → Qbar), (∀ i, Generated D (a i)) ∧
    ∀ b : ℕ, (∀ i, (a i)^b = 1) → act g ^ b = 1

attribute [instance] FiniteType.group

variable {J : Subgroup GQ}

theorem FiniteType.kill (M : FiniteType J D) {e : ℕ} (g : J) :
    M.act g ^ inertiaPower e D = 1 := by
  obtain ⟨n,a,ha,h⟩ := M.diagonal g
  apply h
  intro i
  rw [inertiaPower,mul_comm,pow_mul,(ha i).killed,one_pow]

/-- Description of inertia after adjoining an e·(2D)!-th root of
the uniformizer. The tame quotient is multiplied by that index. -/
structure Restriction (M : FiniteType J D) (ℓ B : ℕ) where
  W : Subgroup J
  restricted : Subgroup J
  wild : ∀ w ∈ W, ∃ m : ℕ, M.act w ^ (ℓ^m) = 1
  tame : ∀ g ∈ restricted, ∃ w ∈ W, ∃ t : J, g = w * t^B

theorem Restriction.trivial {M : FiniteType J D}
    (U : Restriction M ℓ (inertiaPower e D)) (hp : ℓ.Prime)
    (he : 0 < e) (hb : inertiaPower e D < ℓ) : U.restricted ≤ M.act.ker := by
  intro g hg
  obtain ⟨w,hw,t,rfl⟩ := U.tame g hg
  obtain ⟨m,hm⟩ := U.wild w hw
  have hc := (Nat.coprime_of_lt_prime (power_pos he D).ne' hb hp).pow_left m
  have hk := (pow_eq_one_iff_of_coprime hc).mp ⟨hm,M.kill (e := e) w⟩
  rw [MonoidHom.mem_ker,map_mul,map_pow,hk,M.kill,one_mul]

def halfWidth := 248*58

theorem interval {i d : ℕ} (hi : i ≤ 248) (hd : d ≤ 58)
    (a : ℤ) (ha : a.natAbs ≤ i*d) :
    0 ≤ a + (halfWidth:ℤ) ∧ a + (halfWidth:ℤ) ≤ 2*(halfWidth:ℤ) := by
  have h : a.natAbs ≤ halfWidth := ha.trans (Nat.mul_le_mul hi hd)
  omega

/-- The two p-adic comparison inputs are kept separate. The digit statement
is needed only for the restriction of the particular line in the reduction. -/
structure Local (U : Tame J ℓ) (e D : ℕ) (f χ : GQ →* kˣ) where
  M : FiniteType J D
  R : Restriction M ℓ (inertiaPower e D)
  i : ℕ
  d : ℕ
  exterior : i ≤ 248
  dimension : d ≤ 58
  weights : Set ℤ
  weight : ∀ a ∈ weights, a.natAbs ≤ i*d
  semistable : Prop
  descent : R.restricted ≤ M.act.ker → semistable
  lattice : semistable → (∀ a ∈ weights, 0 ≤ a + (halfWidth:ℤ) ∧
    a + (halfWidth:ℤ) ≤ 2*(halfWidth:ℤ)) → 2*halfWidth ≤ ℓ-2 →
    inertiaPower e D*(2*halfWidth) < ℓ-1 → DigitsAt U.τ ℓ (inertiaPower e D) halfWidth f χ

theorem Local.bound {U : Tame J ℓ} {f χ : GQ →* kˣ}
    (A : Local U e D f χ) (hp : ℓ.Prime) (he : 0 < e)
    (hl : inertiaPower e D*(2*halfWidth) < ℓ-1) :
    DigitsAt U.τ ℓ (inertiaPower e D) halfWidth f χ := by
  have hb : inertiaPower e D < ℓ := by
    have := Nat.le_mul_of_pos_right (inertiaPower e D) (by decide : 0 < 2*halfWidth)
    omega
  have hw := Nat.le_mul_of_pos_left (2*halfWidth) (power_pos he D)
  exact A.lattice (A.descent (A.R.trivial hp he hb))
    (fun a ha => interval A.exterior A.dimension a (A.weight a ha)) (by omega) hl

theorem no_l_torsion [CharP k ℓ] (hp : ℓ.Prime) (z : kˣ) (hz : z^ℓ = 1) : z = 1 := by
  have : Fact ℓ.Prime := ⟨hp⟩
  apply Units.ext
  apply frobenius_inj k ℓ
  rw [frobenius_def,← Units.val_pow_eq_pow_val,hz,Units.val_one,map_one]

theorem bounded_power {I : ℕ → Subgroup GQ} [CharP k ℓ]
    (hi : InertiaOrders I) (hp : ℓ.Prime) (he : 0 < e)
    (hl : inertiaPower e D*(2*halfWidth) < ℓ-1)
    {U : Tame (I ℓ) ℓ} {f χ : GQ →* kˣ} (hf : IsOpen (f.ker : Set GQ))
    (hc : IsOpen (χ.ker : Set GQ))
    (ha : ∀ p : ℕ, p.Prime → p ≠ ℓ → ∀ σ ∈ I p, Reduced D (f σ ^ e))
    (hn : ∀ p : ℕ, p.Prime → p ≠ ℓ → I p ≤ χ.ker)
    (A : Local U e D f χ) :
    ∃ c : ℤ, c.natAbs ≤ inertiaPower e D * halfWidth ∧
      ∀ σ, f σ ^ inertiaPower e D = χ σ ^ c :=
  power hp (no_l_torsion hp) (trivial_of_inertia hi _) U f χ hf hc
    (fun p h h' σ hσ => (ha p h h' σ hσ).kill) hn (A.bound hp he hl)

end Adelic
