module

public import PeriodDimension.Shears

@[expose] public section
noncomputable section
namespace PeriodDimension

/-- Finite simultaneous orbit data, with the high column expressed in its
original Betti coordinates. Only the infinitesimal calculation uses the
weight basis. The lower, path and earlier blocks have separate actions. -/
structure Orbit (x : Plane) (s : Finset ℂ) (m p r : ℕ) where
  T : Tangent m p r
  basis : Plane ≃ₗ[ℂ] Plane
  points : Set (Plane × Square m × Square p × Square r)
  start : (basis x,1,1,1) ∈ points
  flow : ∀ a b c f, (a,b,c,f) ∈ T.lie → a*a = 0 → b*b = 0 → c*c = 0 → f*f = 0 →
    ∀ y g h k, (y,g,h,k) ∈ points → ∀ t : ℂ,
      (y + t • a.mulVec y, g + t • (b*g), h + t • (c*h), k + t • (f*k)) ∈ points
  readout : ℂ → (Square m × Square p × Square r) →ₗ[ℂ] ℂ
  period : ∀ y g h k, (y,g,h,k) ∈ points →
    ∃ R : EvalPair, relations R ∧ (∀ z ∈ s, (z,readout z (g,h,k)) ∈ R) ∧
      ∀ i, (x i, basis.symm y i) ∈ R
  entries : ∀ z ∈ s, readout z (1,1,1) = z

variable {x : Plane} {s : Finset ℂ} {m p r : ℕ}

def Orbit.fiber (O : Orbit x s m p r) : Set Plane := {y | (y,1,1,1) ∈ O.points}

theorem Orbit.fixed_action (O : Orbit x s m p r) (a : Square 2)
    (hl : (a,0,0,0) ∈ O.T.lie) (hn : a*a = 0) : stable O.fiber a := by
  intro y hy t
  exact (show (_,1,1,1) ∈ O.points from by
    simpa only [zero_mul,smul_zero,add_zero] using
      O.flow a 0 0 0 hl hn (zero_mul _) (zero_mul _) (zero_mul _) y 1 1 1 hy t)

/-- Each individual plane has large image. Previous blocks are separated by inertia. -/
def Orbit.inputs (O : Orbit x s m p r) (d : ℕ) : Prop :=
  O.T.projects E ∧ O.T.projects F ∧ O.T.separate ∧ O.T.weightData d ∧ O.T.pathFlag

theorem Orbit.change (O : Orbit x s m p r) {d : ℕ} (h : O.inputs d)
    (hx : x ≠ 0) (y : Plane) (hy : y ≠ 0) :
    ∃ R : EvalPair, relations R ∧ (∀ z ∈ s, z ∈ fixed R) ∧ ∀ i, (x i,y i) ∈ R := by
  obtain ⟨he,hf,hs,hw,hp⟩ := h
  obtain ⟨e,f⟩ := Tangent.kernel he hf hs hw hp
  have hm := plane_orbit (O.fixed_action E e E_nil) (O.fixed_action F f F_nil)
    (show O.basis x ∈ O.fiber from O.start) (by simpa) (O.basis y) (by simpa)
  obtain ⟨R,hr,hz,ha⟩ := O.period (O.basis y) 1 1 1 hm
  refine ⟨R,hr,fun z hzs => of_mem ?_,?_⟩
  · have eq := hz z hzs
    rwa [O.entries z hzs] at eq
  · simpa only [LinearEquiv.symm_apply_apply] using ha

def finiteOrbits (d : ℕ) (S : Set ℂ) (x : Plane) : Prop :=
  ∀ s : Finset ℂ, (s : Set ℂ) ⊆ S → ∃ (m p r : ℕ) (O : Orbit x s m p r), O.inputs d

theorem column {d : ℕ} {S : Set ℂ} (ho : finiteOrbits d S x) (hx : x ≠ 0) :
    AlgebraicIndependent (IntermediateField.adjoin A S) x := by
  apply moves.independent
  intro s hs y hy
  obtain ⟨m,p,r,O,h⟩ := ho s hs
  exact O.change h hx y (fun he => hy 0 (congrFun he 0))

end PeriodDimension
