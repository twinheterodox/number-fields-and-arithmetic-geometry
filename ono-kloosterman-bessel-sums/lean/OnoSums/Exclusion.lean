module

public import OnoSums.Characters

@[expose] public section
noncomputable section
namespace OnoSums

section
variable {Γ Δ U : Type} [Group Γ] [Group Δ]
  (p : U → Γ →* PSLtwo) (r : U → Δ →* PSLtwo)

/-- The full group normalizes the connected image. -/
def normalizes :=
  ∀ d g, ∃ g', ∀ i, p i g' = r i d * p i g * (r i d)⁻¹

theorem graph_extension (hp : ∀ i, Function.Surjective (p i)) (hn : normalizes p r)
    {i j : U} {e : PSLtwo ≃* PSLtwo} (he : ∀ g, p i g = e (p j g)) :
    ∀ d, r i d = e (r j d) := by
  intro d
  apply conjugators
  intro z
  obtain ⟨g,rfl⟩ := hp i z
  obtain ⟨g',hg'⟩ := hn d g
  rw [← hg',he,hg',map_mul,map_mul,map_inv,he]

end

open Matrix.GeneralLinearGroup

variable {Γ Δ U : Type} [Group Γ] [Group Δ]

/-- For the specified connected algebraic image, algebraic graph
automorphisms of PSL₂ are inner. This does not impose any condition
on abstract automorphisms whose graphs are not these images. -/
def innerGraphs (p : U → Γ →* PSLtwo) :=
  ∀ i j (e : PSLtwo ≃* PSLtwo), (∀ g, p i g = e (p j g)) →
    ∃ v : PSLtwo, ∀ z, e z = v * z * v⁻¹

/-- The projective quotient, adjoint Hodge–Tate data and the common
determinant in each weight. The index set selects one representative
per quadratic twist class. -/
structure GaloisData (U Δ : Type) [Group Δ] where
  rho : U → Δ →* GLtwo
  proj : GLtwo →* PSLtwo
  onto : Function.Surjective proj
  fiber : ∀ g g', proj g = proj g' → ∃ c : ℂˣ, g = scalar (Fin 2) c * g'
  k : U → ℕ
  weight : ∀ i, 2 ≤ k i
  determinant : ∀ i j, k i = k j → ∀ d, det (rho i d) = det (rho j d)
  HT : (Δ →* PSLtwo) → Set ℤ
  hodge : ∀ i, HT (proj.comp (rho i)) = adjointWeights (k i)
  invariant : ∀ r s, (∃ v, ∀ d, r d = v * s d * v⁻¹) → HT r = HT s
  good : ℕ → Prop
  frob : ℕ → Δ
  a : U → ℕ → ℂ
  trace : ∀ i p, good p → (rho i (frob p)).val.trace = a i p
  dirichlet : ∀ i j v (χ : Δ →* ℂˣ), (∀ d, χ d ^ 2 = 1) →
    (∀ d, rho i d = scalar (Fin 2) (χ d) * (v * rho j d * v⁻¹)) →
    ∃ (s : ℕ) (_ : NeZero s) (ε : DirichletCharacter ℂ s), ε ^ 2 = 1 ∧
      ∀ᶠ p in Filter.atTop, good p → (χ (frob p) : ℂ) = ε (p : ZMod s)
  distinct : ∀ i j, k i = k j → ∀ (s : ℕ) (_ : NeZero s) (ε : DirichletCharacter ℂ s),
    ε ^ 2 = 1 → (∀ᶠ p in Filter.atTop, good p → a i p = ε (p : ZMod s) * a j p) → i = j

def GaloisData.projective (D : GaloisData U Δ) (i : U) := D.proj.comp (D.rho i)

theorem exclude_graphs (p : U → Γ →* PSLtwo) (hp : ∀ i, Function.Surjective (p i))
    (hi : innerGraphs p) (D : GaloisData U Δ) (hn : normalizes p D.projective) :
    ∀ i j, i ≠ j → ∀ e : PSLtwo ≃* PSLtwo, ¬ ∀ g, p i g = e (p j g) := by
  intro i j hij e he
  obtain ⟨v,hv⟩ := hi i j e he
  have hc (d : Δ) : D.projective i d = v * D.projective j d * v⁻¹ :=
    (graph_extension p D.projective hp hn he d).trans (hv _)
  have hh := D.invariant (D.projective i) (D.projective j) ⟨v,hc⟩
  rw [GaloisData.projective,GaloisData.projective,D.hodge,D.hodge] at hh
  have hk := weight_eq (D.weight i) (D.weight j) hh
  obtain ⟨g,rfl⟩ := D.onto v
  have hf (d : Δ) : ∃ c : ℂˣ, D.rho i d = scalar (Fin 2) c * (g * D.rho j d * g⁻¹) := by
    apply D.fiber
    rw [map_mul,map_mul,map_inv]
    exact hc d
  obtain ⟨χ,hχ,hs,ht⟩ := quadratic_traces _ _ g (D.determinant i j hk) hf
  obtain ⟨s,_,ε,hε,hfrob⟩ := D.dirichlet i j g χ hχ hs
  apply hij
  apply D.distinct i j hk s ‹NeZero s› ε hε
  filter_upwards [hfrob] with l hl
  intro h
  rw [← D.trace i l h,← D.trace j l h,ht,hl h]

end OnoSums
