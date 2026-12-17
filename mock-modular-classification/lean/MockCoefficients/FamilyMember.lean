module

public import MockCoefficients.JointClasses

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Eigenforms
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
open Finset Filter UpperHalfPlane
open scoped Classical ComplexConjugate ModularForm Modular
variable {r M N : ℕ}

open Arithmetic Jet Arcs Coordinates IntermediateField
variable {I : Type} {k : I → ℕ} [NeZero N] {K : IntermediateField ℚ ℂ}
variable (P : ∀ r, ∀ s : Weight.Newform r, PrimitivePlane s)

/-- A member may have its own weight, width and principal level. -/
structure Member where
  r : ℕ
  level : ℕ
  w : ℕ
  d : ℕ
  F : ℂ → ℂ
  G : ℂ → ℂ
  form : Maass level r F G
  data : CuspData w d F G
  polar : Polar algs (-(r:ℤ)) (restrictH F)

def Member.coefficients (u : Member) := Arithmetic.sequence u.w u.d u.r u.F u.G

def Fits (m : ℕ) (u : Member) : Prop := u.level ∣ m ∧ u.w ∣ m

omit [NeZero N] in
theorem common_level [Finite I] (u : I → Member) :
    ∃ m : ℕ, 5 ≤ m ∧ ∀ i, Fits m (u i) := by
  let := Fintype.ofFinite I
  let D := ∏ i, (u i).level * (u i).w
  have hD : 0 < D := Finset.prod_pos fun i _ => mul_pos (u i).form.level
    (by exact_mod_cast (u i).data.width)
  refine ⟨5 * D,by omega,fun i => ?_⟩
  have hi : (u i).level * (u i).w ∣ D :=
    Finset.dvd_prod_of_mem (fun j => (u j).level * (u j).w) (mem_univ i)
  have hm := hi.trans (dvd_mul_left D 5)
  exact ⟨(dvd_mul_right ..).trans hm,(dvd_mul_left ..).trans hm⟩

theorem Member.atLevel (u : Member) (h : Fits N u) : Maass N u.r u.F u.G := by
  have hn := NeZero.pos N
  obtain ⟨j,hj⟩ := h.1
  rw [hj,mul_comm]
  exact raise_level u.form (Nat.pos_of_mul_pos_left (hj ▸ hn))

theorem member_field (u : Member) (h : Fits N u)
    (hself : ∀ r, ∀ s : Weight.Newform r, SelfCM s → CM s)
    (hk : algs ≤ K) (hi : jointIndependent P K (N^2)) :
    ∃ g : CuspSpace (N^2) u.r, restrictH (newShadow N u.r u.G) = (g : ℍ → ℂ) ∧
      generated algs u.coefficients = generated algs (activeRatio (P u.r) g) := by
  obtain ⟨e,g,_,hg,hr,_⟩ := period_rank (P u.r) (hself _) hk (hi.weight _)
    (u.atLevel h) u.data h.2
  rw [(polar_eq_algs u.form).mpr u.polar] at hr
  obtain ⟨_,he,_⟩ := hr
  exact ⟨g,hg,he⟩

set_option maxHeartbeats 540000 in
theorem family_degree [Finite I] (u : I → Member) (h : ∀ i, Fits N (u i))
    (hself : ∀ r, ∀ s : Weight.Newform r, SelfCM s → CM s)
    (hk : algs ≤ K) (hi : jointIndependent P K (N^2)) :
    ∃ g : ∀ i, CuspSpace (N^2) (u i).r,
      (∀ i, restrictH (newShadow N (u i).r (u i).G) = (g i : ℍ → ℂ)) ∧
      Algebra.trdeg K (adjoin K (Set.range (fun x : I × ℕ => (u x.1).coefficients x.2))) =
        (Nat.card (occupied (k := fun i => (u i).r) g) : Cardinal) := by
  choose g hg he using fun i => member_field P (u i) (h i) hself hk hi
  exact ⟨g,hg,union_degree (k := fun i => (u i).r) (a := fun i => (u i).coefficients) g hk hi he⟩

end Eigenforms
end MockCoefficients
