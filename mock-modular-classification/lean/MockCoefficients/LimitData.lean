module

public import MockCoefficients.LimitPart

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

open Coordinates Jet Filter
open scoped Topology
variable {M r w d : ℕ} {F G : ℂ → ℂ} {a : ℂ}

theorem StrictPolar.sum {ι : Type} {u : ι → ℍ → ℂ} {s : Finset ι}
    (h : ∀ i ∈ s, StrictPolar (u i)) : StrictPolar (∑ i ∈ s, u i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact .add (h i (Finset.mem_insert_self ..))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem limit_expansion (h : Expansion w d f) :
    LimitPart f (entry w d f d) := by
  have hw : 0 < (w:ℚ) := by exact_mod_cast h.width
  refine ⟨polarPart w d f,?_,tail_tendsto h⟩
  have e : polarPart w d f = ∑ i ∈ Finset.range d, entry w d f i •
      exponential (frequency w d i) := by
    funext z
    simp only [polarPart,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,frequency_term,
      Rat.cast_natCast]
  rw [e]
  exact StrictPolar.sum fun i hi => .smul _ (.term (div_pos
    (sub_pos.mpr (by exact_mod_cast Finset.mem_range.mp hi)) hw))

theorem limit_part (c : CuspData w d F G) (h : WithShadow r F G) :
    LimitPart (restrictH F) (positivePart w d r F G 0) := by
  have he := limit_expansion (w := w) (c.expansion h)
  let U := correction w r (shadowCoeff w G)
  have hu : LimitPart (restrictH U) 0 := ⟨0,.zero,by rw [sub_zero]; exact (c.tail h).zero⟩
  have hx := he.add hu
  rw [add_zero,show restrictH (plus w r F G) + restrictH U = restrictH F from by
    funext z; simp [restrictH,plus,U]] at hx
  simpa only [positivePart,Jet.coeff,zero_add] using hx

theorem weak_limit (hf : Weak N k f) : LimitPart f (rows N f 0) := by
  obtain ⟨d,hd⟩ := clear_weak hf
  have he := limit_expansion (w := N) (hd d le_rfl)
  rwa [entry_rows (hd d le_rfl),sub_self] at he

theorem negative_constant (hf : Weak N k f) (hk : k < 0)
    (hp : Polar algs k f) (ha : LimitPart f a) : a ∈ algs := by
  rw [ha.unique (weak_limit hf)]
  apply (Fields.fixed_iff_mem algs _).mp
  intro σ
  obtain ⟨g,hg⟩ := hf.exists_conjugate σ.toRingEquiv
  have hb := conjugate_bounded hf hp (σ := σ) hg
  have hw := hg.right.sub hf
  have hz := ModularForm.isZero_of_neg_weight hk (bundle hw.fixed hw.holo hb)
  have he : g-f = 0 := congrArg (fun x : ModularForm (CongruenceSubgroup.Gamma N) k =>
    (x : ℍ → ℂ)) hz
  have hx := congrFun (congrArg (rows N) (sub_eq_zero.mp he)) 0
  rw [rows,rows,← hg.infinity,auto_coeff] at hx
  exact hx
end Arithmetic
end MockCoefficients
