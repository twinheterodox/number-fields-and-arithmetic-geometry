module

public import MockCoefficients.ZeroShadow
public import MockCoefficients.PrimitiveGrowth

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Arithmetic

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open UpperHalfPlane ModularForm CongruenceSubgroup MatrixGroups LaurentSeries
open scoped Classical ModularForm Modular Manifold
open Arcs
variable {N : ℕ} [NeZero N] {k : ℤ} {f g : ℍ → ℂ}

open Coordinates Filter
open scoped Topology

/-- The constant is the limit after removal of a finite combination of
strictly growing rational exponentials. This is independent of period. -/
inductive StrictPolar : (ℍ → ℂ) → Prop
  | zero : StrictPolar 0
  | term {t : ℚ} : 0 < t → StrictPolar (exponential t)
  | add {f g : ℍ → ℂ} : StrictPolar f → StrictPolar g → StrictPolar (f+g)
  | smul (a : ℂ) {f : ℍ → ℂ} : StrictPolar f → StrictPolar (a • f)

def LimitPart (f : ℍ → ℂ) (a : ℂ) :=
  ∃ p, StrictPolar p ∧ Tendsto (f-p) atImInfty (𝓝 a)

variable {a b : ℂ}

theorem StrictPolar.expand (hf : StrictPolar f) :
    ∃ s : Finset ℚ, (∀ t ∈ s, 0 < t) ∧
      ∀ u : Finset ℚ, s ⊆ u → ∃ c : ℚ → ℂ, f = principalSum u c := by
  induction hf with
  | zero =>
    refine ⟨∅,by simp,fun u _ => ⟨fun _ => 0,?_⟩⟩
    funext z
    simp [principalSum]
  | @term r hr =>
    refine ⟨{r},by simpa,fun u hu => ⟨fun t => if t = r then 1 else 0,?_⟩⟩
    have h := hu (Finset.mem_singleton_self r)
    funext z
    simp [principalSum,ite_mul,h]
  | add _ _ hf hg =>
    obtain ⟨s,hs,hf⟩ := hf
    obtain ⟨t,ht,hg⟩ := hg
    refine ⟨s ∪ t,fun r hr => (Finset.mem_union.mp hr).elim (hs r) (ht r),fun u hu => ?_⟩
    obtain ⟨a,rfl⟩ := hf u (Finset.subset_union_left.trans hu)
    obtain ⟨b,rfl⟩ := hg u (Finset.subset_union_right.trans hu)
    refine ⟨a+b,?_⟩
    funext z
    simp [principalSum,add_mul,Finset.sum_add_distrib]
  | smul a _ hf =>
    obtain ⟨s,hs,hf⟩ := hf
    refine ⟨s,hs,fun u hu => ?_⟩
    obtain ⟨b,rfl⟩ := hf u hu
    refine ⟨a • b,?_⟩
    funext z
    simp [principalSum,mul_assoc,Finset.mul_sum]

theorem StrictPolar.trivial (hf : StrictPolar f) (hb : IsBoundedAtImInfty f) : f = 0 := by
  obtain ⟨s,hs,he⟩ := hf.expand
  obtain ⟨c,rfl⟩ := he s le_rfl
  funext z
  exact Finset.sum_eq_zero fun t ht => by rw [principalSum_zero hs hb t ht,zero_mul]

theorem LimitPart.add (hf : LimitPart f a) (hg : LimitPart g b) : LimitPart (f+g) (a+b) := by
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨q,hq,ht⟩ := hg
  exact ⟨p+q,hp.add hq,by rw [show f+g-(p+q) = (f-p)+(g-q) by abel]; exact he.add ht⟩

theorem LimitPart.smul (hf : LimitPart f a) (c : ℂ) : LimitPart (c • f) (c*a) := by
  obtain ⟨p,hp,he⟩ := hf
  exact ⟨c • p,hp.smul c,by rw [← smul_sub]; exact he.const_mul c⟩

theorem LimitPart.unique (hf : LimitPart f a) (hg : LimitPart f b) : a = b := by
  have h := hf.add (hg.smul (-1))
  rw [neg_one_smul,add_neg_cancel,neg_one_mul,← sub_eq_add_neg] at h
  obtain ⟨p,hp,he⟩ := h
  rw [zero_sub] at he
  have hz := (hp.smul (-1)).trivial (by rw [neg_one_smul]; exact he.isBigO_one ℝ)
  rw [neg_one_smul] at hz
  rw [hz] at he
  exact sub_eq_zero.mp (tendsto_nhds_unique he tendsto_const_nhds)

theorem LimitPart.move_of (hf : LimitPart f a) {x : ℚ} (hx : 0 < x) (y : ℚ) :
    LimitPart (f ∘ move hx y) a := by
  obtain ⟨p,hp,he⟩ := hf
  refine ⟨p ∘ move hx y,?_,he.comp (move_tendsto hx y)⟩
  clear he
  induction hp with
  | zero => exact .zero
  | @term r hr =>
    rw [show exponential r ∘ move hx y = rot (-r*y) • exponential (r*x) from
      funext (exponential_move hx y r)]
    exact .smul _ (.term (mul_pos hr hx))
  | add _ _ h g => exact .add h g
  | smul c _ h => exact .smul c h
end Arithmetic
end MockCoefficients
