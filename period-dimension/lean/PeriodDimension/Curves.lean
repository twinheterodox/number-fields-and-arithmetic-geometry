module

public import PeriodDimension.Tower
public import PeriodDimension.Minimum

@[expose] public section
noncomputable section
namespace PeriodDimension

open Set MeasureTheory IntermediateField

abbrev Word (n : ℕ) := Fin n → ℝ → ℂ
abbrev Words := (n : ℕ) → Set (Word n)

def iterated {n : ℕ} (w : Word n) : ℂ :=
  ∫ t : Fin n → ℝ in {t | StrictMono t ∧ ∀ i, t i ∈ Ioo 0 1}, ∏ i, w i (t i)

def curves (W : Words) : Set ℂ := {z | ∃ n, ∃ w ∈ W n, z = iterated w}

/-- W contains the pullbacks with ordinary algebraic endpoints and D those with
distinct endpoints. The second alternative cuts a loop after adjoining a path
and its inverse, using concatenation and cancellation of backtracking. -/
def chen (W D : Words) : Prop := ∀ n, ∀ w ∈ W n, w ∈ D n ∨
  ∃ (u : (i : Fin (n+1)) → Word i.val) (v : (i : Fin (n+1)) → Word (n-i.val)),
    (∀ i, u i ∈ D i.val ∧ v i ∈ D (n-i.val)) ∧
    iterated w = ∑ i, iterated (u i) * iterated (v i)

def enlarged (d : ℕ) (W : Words) := algebraicClosure (adjoin A (volumes d ∪ curves W)) ℂ

theorem curve_field {W D : Words} (h : chen W D)
    (K : IntermediateField A ℂ) (hs : curves D ⊆ K) : curves W ⊆ K := by
  rintro _ ⟨n,w,hw,rfl⟩
  rcases h n w hw with hd | ⟨u,v,hv,he⟩
  · exact hs ⟨n,w,hd,rfl⟩
  rw [he]
  exact K.sum_mem fun i _ => K.mul_mem (hs ⟨_,_,(hv i).1,rfl⟩) (hs ⟨_,_,(hv i).2,rfl⟩)

theorem lower_field {P : ℕ → Set ℂ} (hc : cylinders) (R : Resolution P)
    {W D : Words} (h : chen W D) (d : ℕ) :
    volumes d ∪ curves W ⊆ adjoin A (P d ∪ curves D) := by
  have h1 : P d ∪ curves D ⊆ adjoin A (P d ∪ curves D) := subset_adjoin A _
  exact union_subset ((volume_span hc R d).trans (span_in_field _ (subset_union_left.trans h1)))
    (curve_field h _ (subset_union_right.trans h1))

variable {m p r d : ℕ} {T : Tangent m p r}

/-- Stratum dimensions, codimensions, and Hodge indices in a weight basis. -/
def Tangent.hodge (T : Tangent m p r) (d : ℕ) : Prop :=
  ∃ (dim cod j : Fin m → ℕ) (c : Square p) (z : Square r),
    (∀ i, dim i + cod i ≤ d ∧ j i ≤ dim i) ∧
    (Matrix.diagonal ![((d+1:ℕ) : ℂ),0],
      Matrix.diagonal (fun i => ((j i + cod i : ℕ) : ℂ)), c, z) ∈ T.lie

/-- In a filtration basis every entry on or below the diagonal factors
infinitesimally through the action on the cohomology of the curves. -/
def Tangent.graded (T : Tangent m p r) : Prop :=
  ∀ i j : Fin p, j ≤ i → ∃ L : Square m →ₗ[ℂ] ℂ,
    ∀ a b c z, (a,b,c,z) ∈ T.lie → c i j = L b

theorem Tangent.hodge.weights (h : T.hodge d) : T.weightData d := by
  obtain ⟨dim,cod,j,c,z,hb,he⟩ := h
  exact ⟨fun i => j i + cod i,c,z,fun i =>
    (Nat.add_le_add_right (hb i).2 _).trans (hb i).1,he⟩

theorem Tangent.graded.flag (h : T.graded) : T.pathFlag := by
  intro a c z he i j hij
  obtain ⟨L,hL⟩ := h i j (Fin.le_def.mpr (Nat.le_of_lt_succ hij))
  rw [hL a 0 c z he,map_zero]

end PeriodDimension
