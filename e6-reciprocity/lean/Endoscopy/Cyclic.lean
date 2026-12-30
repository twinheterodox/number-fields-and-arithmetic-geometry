module

public import Endoscopy.Sectors
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section
noncomputable section
namespace Endoscopy
open Finset

/-- At good places over M the projective ratios are detected by
raising the ambient class to the residue degree. The degree indices
over K and M allow isobaric summands with repetitions. -/
structure Tower (n : ℕ) where
  B : Type
  small : Fin n → ℕ
  constituents : Fin n → B
  dim : B → ℕ
  Γ : Type
  G : Type
  U : Type
  [gg : Group Γ]
  [cg : Group G]
  [cu : Group U]
  rep : Γ →* G
  embed : U →* G
  inj : Function.Injective embed
  frob : ℕ → Γ
  degree : ℕ → ℕ
  residue : ∀ v, frob v ^ degree v = 1
  satake : ℕ → U
  compare : ∀ v, ∃ g, g * embed (satake v) = rep (frob v) * g
  value : B → ℕ → ℕ → ℂ
  restriction : ∀ v, satake v ^ degree v = 1 →
    ∃ a, ∀ i k, value (constituents i) v k = a

  pole : B → ℕ
  rankin : ∀ i, pole (constituents i) = 1
  euler : ∀ i, (∀ v j k, value (constituents i) v j = value (constituents i) v k) → pole (constituents i) = dim (constituents i)^2
  unique : ∀ i j, dim (constituents i) = 1 → dim (constituents j) = 1 →
    (∀ v, value (constituents i) v 0 = value (constituents j) v 0) → constituents i = constituents j
  cyclic : ∀ i, small i = 1 ∨ 1 < dim (constituents i) ∨ ∃ j, constituents j ≠ constituents i

attribute [instance] Tower.gg Tower.cg Tower.cu

def Tower.characters {n : ℕ} (b : Tower n) : Prop :=
  (∀ i, b.small i = 1) ∧ (∀ i j, b.constituents i = b.constituents j)

theorem Tower.linear {n : ℕ} (b : Tower n) : b.characters := by
  have h (v : ℕ) (i j : Fin n) (k l : ℕ) :
      b.value (b.constituents i) v k = b.value (b.constituents j) v l := by
    have e : b.satake v ^ b.degree v = 1 := by
      apply b.inj
      obtain ⟨g,hg⟩ := b.compare v
      have aux (n : ℕ) : g * b.embed (b.satake v)^n = b.rep (b.frob v)^n * g := by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ,pow_succ,← mul_assoc,ih,mul_assoc,hg,mul_assoc]
      have e := aux (b.degree v)
      rw [← map_pow b.rep,b.residue,map_one,one_mul] at e
      rw [map_pow,map_one]
      exact mul_left_cancel (e.trans (mul_one g).symm)
    obtain ⟨_,ha⟩ := b.restriction v e
    exact (ha i k).trans (ha j l).symm
  have d (i) : b.dim (b.constituents i) = 1 := by
    have hd := (b.euler i (fun v => h v i i)).symm.trans (b.rankin i)
    nlinarith
  have u (i j) := b.unique i j (d i) (d j) fun v => h v i j 0 0
  refine ⟨fun i => ?_,u⟩
  rcases b.cyclic i with one|more|⟨j,hj⟩
  · exact one
  · exact absurd (d i) (ne_of_gt more)
  · exact absurd (u j i) hj

/-- X is the Hecke character group of K. Y is the Hecke character
group of the ground field. The two lists are indexed by the same
inertial labelling after transport of the linear type. -/
structure Ratios (n m : ℕ) where
  X : Type
  Y : Type
  M : Type
  T : Type
  [cx : CommGroup X]
  [cy : CommGroup Y]
  [cm : CommGroup M]
  [ct : CommGroup T]
  res : X →* M
  inertia : X →* T
  action : X →* X
  bc : Y →* X
  exponent : ∀ a, res a = 1 → a^m = 1
  generator : ∀ a, res a = 1 → inertia a = 1 → a = 1
  descend : ∀ a, action a = a → ∃ b, bc b = a
  x : Fin n → X
  y : Fin n → X
  predict : ∀ i j, res (y i) = res (y j)
  q : ℕ
  large : 37 < q
  green : Prop
  regular : ¬green → 2*n*(q^n-1) ≤ 4*n^2*(q^(n/3)-1)
  localType : green → ∀ i j, inertia (x i / x j) = inertia (y i / y j)
  sx : Equiv.Perm (Fin n)
  sy : Equiv.Perm (Fin n)
  ax : ∀ i, action (x i) = x (sx i)
  ay : ∀ i, action (y i) = y (sy i)

attribute [instance] Ratios.cx Ratios.cy Ratios.cm Ratios.ct

namespace Ratios
variable {n m : ℕ} (r : Ratios n m)

private theorem bound (x : ℕ) (hx : 37 < x) (n : ℕ) (hn : n = 3 ∨ n = 9) :
    4*n^2*(x^(n/3)-1) < 2*n*(x^n-1) := by
  have h (y : ℕ) (hy : 37 < y) : 18*(y-1) < y^3-1 := by
    have : 19*y ≤ y^3 := by nlinarith [Nat.mul_le_mul_right y (show 19 ≤ y^2 by nlinarith)]
    omega
  rcases hn with rfl | rfl
  · norm_num
    have := h x hx
    omega
  · norm_num
    have he := h (x^3) (by nlinarith [show x ≤ x^3 by exact Nat.le_self_pow (by decide) x])
    rw [← pow_mul] at he
    norm_num at he
    omega

theorem ratio (hn : n = 3 ∨ n = 9) (same : ∀ i j, r.res (r.x i) = r.res (r.x j)) (i j) :
    r.x i / r.x j = r.y i / r.y j := by
  have g : r.green := by
    by_contra ne
    exact (bound r.q r.large n hn).not_ge (r.regular ne)
  apply div_eq_one.mp
  exact r.generator _ (by simp [same i j,r.predict i j])
    (by rw [map_div,r.localType g]; simp)

private theorem invariant (v : Fin n → r.X) (σ : Equiv.Perm (Fin n))
    (h : ∀ i, r.action (v i) = v (σ i)) :
    r.action (∏ i, v i) = ∏ i, v i := by
  rw [map_prod]
  simp_rw [h]
  exact Equiv.prod_comp σ v

theorem lift (hn : n = 3 ∨ n = 9) (cop : n.Coprime m)
    (same : ∀ i j, r.res (r.x i) = r.res (r.x j)) :
    ∃ b, ∀ i, r.x i = r.bc b * r.y i := by
  let j : Fin n := ⟨0,by omega⟩
  let a := r.x j / r.y j
  have eq (i) : r.x i = a * r.y i := by
    calc
      r.x i = (r.x i / r.x j) * r.x j := (div_mul_cancel _ _).symm
      _ = a * r.y i := by rw [r.ratio hn same i j]; simp only [a,div_eq_mul_inv]; ac_rfl
  have norm : a^n = (∏ i, r.x i) / (∏ i, r.y i) := by
    simp_rw [eq,prod_mul_distrib]
    simp
  have ha : r.action a = a := by
    have h1 : (r.action a / a)^n = 1 := by
      rw [div_pow,← map_pow,norm,map_div,r.invariant r.x r.sx r.ax,
        r.invariant r.y r.sy r.ay]
      simp
    have h2 : (r.action a / a)^m = 1 := by
      apply r.exponent
      rw [map_div,div_eq_one]
      dsimp [a]
      rw [map_div,r.ax,r.ay,map_div,map_div,same (r.sx j) j,r.predict (r.sy j) j]
    apply div_eq_one.mp
    have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2)
    rw [cop.gcd_eq_one] at hd
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hd)
  obtain ⟨b,hb⟩ := r.descend a ha
  exact ⟨b,fun i => by rw [hb,eq i]⟩

end Ratios

structure Linear (n m : ℕ) where
  b : Tower n
  r : Ratios n m
  matchM : b.characters → ∀ i j, r.res (r.x i) = r.res (r.x j)
  twist : r.Y → Prop
  fibre : ∀ b, (∀ i, r.x i = r.bc b * r.y i) →
    ∃ c, r.bc c = 1 ∧ twist (b*c)

theorem Linear.rigid {n m : ℕ} (l : Linear n m) (hn : n = 3 ∨ n = 9) (cop : n.Coprime m) :
    ∃ c, l.twist c := by
  obtain ⟨b,hb⟩ := l.r.lift hn cop (l.matchM l.b.linear)
  obtain ⟨c,_,hc⟩ := l.fibre b hb
  exact ⟨_,hc⟩

end Endoscopy
