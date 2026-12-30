module

public import Endoscopy.Reciprocity

@[expose] public section
noncomputable section
namespace Endoscopy

/-- Theorem 1. The nine integer multiplicities have the prescribed row
totals. Each smaller group has a cusp meeting all the tests at once. -/
theorem endoscopic_nonvanishing {D : Level} {A : D.Lists} {d : Level.Traces A}
    {l : ℕ} (f : Monomial D l) (input : f.Ready → Level.Comparison d (19*l)) :
    d.Forces := by
  have hm : Allowed (19*l) := by
    rcases f.pair with ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e] <;> unfold Allowed <;> omega
  exact Level.nonvanishing hm (input f.ready)

/-- Theorem 2. Ellipticity, exact image and ramification, and one
cuspidal representation for the entire list of unramified primes. -/
theorem reciprocity {a : Arithmetic} (v : a.Realization) (k : a.Kummer) (e : a.Examples) :
    v.Result 647429 ∧ v.Result 4583 ∧ {q | a.good q ∧ v.Result q}.Infinite := by
  refine ⟨v.atPrime (l := 13) (Or.inl ⟨rfl,e.big,rfl,e.units⟩),
    v.atPrime (l := 691) (Or.inr ⟨rfl,rfl,e.small,rfl,e.partialUnits⟩),?_⟩
  exact (a.infinite k).mono (fun _ h => ⟨h,v.atPrime (l := 13) (Or.inl ⟨rfl,h⟩)⟩)

end Endoscopy
