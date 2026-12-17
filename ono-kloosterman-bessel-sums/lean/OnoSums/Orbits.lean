module

public import OnoSums.Transfer

@[expose] public section
noncomputable section
namespace OnoSums

open IntermediateField NormedSpace

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
variable {ι : Type}

/-- P goes from de Rham to Betti, Q is the reverse comparison, and C
is the linear involution on Betti coordinates. -/
structure Systems (ι : Type) where
  d : ι → ℕ
  P : (i : ι) → Mat (d i)
  Q : (i : ι) → Mat (d i)
  C : (i : ι) → Mat (d i)
  pq : ∀ i, P i * Q i = 1
  qp : ∀ i, Q i * P i = 1
  invol : ∀ i, C i * C i = 1
  rational : ∀ i j k, ∃ q : ℚ, C i j k = q

def single (B : Systems ι) (i : ι) := B.Q i * B.C i * B.P i

def svField (B : Systems ι) (i : ι) : IntermediateField A ℂ :=
  IntermediateField.adjoin A {z | ∃ j k, single B i j k = z}

def paired {n : ℕ} (R : Paired) (M N : Mat n) : Prop :=
  ∀ i j, (M i j,N i j) ∈ R

/-- Lie algebra and orbit hypotheses on a finite set of systems.
The last coordinate is the differential of the Tate character.
We use the Tate coordinate divided by the algebraic constant 2i.
The two matrix coordinates include the contragredient system. -/
def finiteOrbit (B : Systems ι) (s : Finset ι) : Prop :=
  ∃ L : Submodule ℂ (((i : ι) → Mat (B.d i)) × ℂ),
    (∃ X, (X, (1 : ℂ)) ∈ L) ∧
    (∀ X a, (X,a) ∈ L → ((fun i => B.C i * X i * B.C i), a) ∈ L) ∧
    ∀ X a, (X,a) ∈ L → ∃ R : Paired, Preserves R ∧
      ((Real.pi : ℂ),Complex.exp a * (Real.pi : ℂ)) ∈ R ∧
      ∀ i ∈ s, paired R (B.P i) (exp (X i) * B.P i) ∧
        paired R (B.Q i) (B.Q i * exp (-X i))

def orbit (B : Systems ι) := ∀ s : Finset ι, finiteOrbit B s

variable {n : ℕ} {R : Paired} {M M' N N' : Mat n}

theorem paired.mul (hm : paired R M M') (hn : paired R N N') :
    paired R (M * N) (M' * N') := by
  intro i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  suffices ∀ s : Finset (Fin n), (∑ k ∈ s, M i k * N k j,∑ k ∈ s, M' i k * N' k j) ∈ R from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact R.zero_mem
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk,Finset.sum_insert hk]
    exact R.add_mem (R.mul_mem (hm i k) (hn k j)) ih

theorem paired.conj (B : Systems ι) (i : ι) (R : Paired) : paired R (B.C i) (B.C i) := by
  intro j k
  obtain ⟨q,h⟩ := B.rational i j k
  rw [h]
  have eq : (algebraMap A ℂ) (q : A) = (q : ℂ) := map_ratCast _ _
  rw [← eq]
  exact R.algebraMap_mem (q : A)

theorem invariant_single {X C : Mat n} (h : Commute C X) :
    exp (-X) * C * exp X = C := by
  rw [mul_assoc,h.exp_right.eq,← mul_assoc,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_left,neg_add_cancel,
    exp_zero,one_mul]

theorem fixed_entries (B : Systems ι) (i : ι) (X : Mat (B.d i))
    (hc : Commute (B.C i) X)
    (hp : paired R (B.P i) (exp X * B.P i))
    (hq : paired R (B.Q i) (B.Q i * exp (-X))) : svField B i ≤ fixed R := by
  have h := (hq.mul (paired.conj B i R)).mul hp
  rw [mul_assoc (B.Q i) (exp (-X)),mul_assoc (B.Q i) (exp (-X) * B.C i),
    ← mul_assoc (exp (-X) * B.C i) (exp X),invariant_single hc,← mul_assoc (B.Q i)] at h
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨j,k,rfl⟩
  exact of_mem (h j k)

theorem symmetric_commutes (B : Systems ι) (i : ι) (X : Mat (B.d i)) :
    Commute (B.C i) (X + B.C i * X * B.C i) := by
  show _ * _ = _ * _
  rw [mul_add,add_mul,← mul_assoc,← mul_assoc,B.invol,one_mul,
    mul_assoc _ (B.C i) (B.C i),B.invol,mul_one,add_comm]

def moved (n : ℕ) := Complex.exp ((n : ℂ) * 2) * (Real.pi : ℂ)

theorem fixed_field {B : Systems ι} (ho : orbit B) (s : Finset ι) (n : ℕ) :
    ∃ R : Paired, Preserves R ∧ ((Real.pi : ℂ),moved n) ∈ R ∧
      (⨆ i ∈ s, svField B i) ≤ fixed R := by
  obtain ⟨L,⟨X,hX⟩,hc,hp⟩ := ho s
  let Y := fun i => X i + B.C i * X i * B.C i
  have hY : (Y,(1:ℂ)+1) ∈ L := L.add_mem hX (hc X 1 hX)
  have hZ : ((fun i => (n : ℂ) • Y i), (n : ℂ) * (1+1)) ∈ L := L.smul_mem (n : ℂ) hY
  obtain ⟨R,hr,ha,h⟩ := hp _ _ hZ
  refine ⟨R,hr,by simpa [moved,one_add_one_eq_two] using ha,?_⟩
  refine iSup_le fun i => iSup_le fun hi => ?_
  exact fixed_entries B i _ ((symmetric_commutes B i (X i)).smul_right (n:ℂ))
    (h i hi).1 (h i hi).2

end OnoSums
