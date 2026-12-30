module

public import Endoscopy.Transfer

@[expose] public section
noncomputable section
namespace Endoscopy.Level
open Finset

/-- The common input at one choice of the arithmetic data. No
uniqueness condition on the linear list or equality of sector traces. -/
structure Comparison {D : Level} {A : D.Lists} (d : Traces A) (m : ℕ) where
  b : LinearSource d.p
  projective : ∀ k, relevant d.p k → Projective d b k m
  kernel : A.h.I → Prop
  residual : ∀ k, relevant d.h k → Residual m (kernel k)
  det : Determinant
  action : det.Identifies → (∀ k, relevant d.h k → kernel k) →
    ∀ F, A.good F → ∀ i, Action (d.h.trace F i) (d.p.trace F i)
  rows : ∀ F, A.good F → Arthur d.u (d.g.trace F) (d.h.trace F)
  cols : ∀ F, A.good F → Arthur d.u (fun i j => d.g.trace F j i) (d.j.trace F)

theorem nonvanishing {D : Level} {A : D.Lists} {d : Traces A} {m : ℕ}
    (hm : Allowed m) (e : Comparison d m) : d.Forces := by
  obtain ⟨F,hF⟩ := A.filter
  have a := e.action e.det.sectors (fun k h => (e.residual k h).kill hm) F hF
  exact d.force_cusps hF (e.rows F hF).apply (e.cols F hF).apply
    (sector e.b (fun k f g => (e.projective k ⟨f,g⟩).only hm)
      hF.2.1 hF.2.2.2 (fun i => (a i).blocks))

end Endoscopy.Level
