module

public import Endoscopy.Restriction

@[expose] public section
noncomputable section
namespace Endoscopy.Ray

variable {q l : ℕ} {r : Ray q} {F : Finset ℕ}
  {o : Orbits q l F r.split} {z : o.Point} {v : r.Spectrum} [Fact l.Prime]

/-- A restricted constituent before removal of the varying prime.
The angular data there come from the selected Jacquet character.
The spherical line at s is not presupposed. -/
structure Constituent (v : r.Spectrum) (z : o.Point) where
  i : v.cusp
  compact : v.compact i
  zero : v.zero i
  ordinary : ∀ p, Endoscopy.ordinary q z.s p → v.spherical i p
  lin : Linear 3 (19*l)
  pair : ℕ → Pair (ConjClasses r.E)
  satake : ∀ p, Endoscopy.ordinary q z.s p → v.satake i p = (pair p).proj (pair p).y
  expected : ∀ p, Endoscopy.ordinary q z.s p → (pair p).proj (pair p).x = r.target p
  angular : (pair z.s).proj (pair z.s).x = ConjClasses.mk 1
  untwist : ∀ c, lin.twist c → ∀ p, p ∈ F ∨ p = z.s → (pair p).oriented
  atS : (pair z.s).Auxiliary l
  generator : atS.scale ≠ 0
  uniformizer : ConjClasses r.E
  subquotient : ConjClasses r.E → ConjClasses r.E → Prop
  flag : subquotient ((pair z.s).proj (pair z.s).y) uniformizer
  weyl : Type
  reflection : weyl → Prop
  trivial : ∀ w, reflection w
  irreducible : Prop
  keys : (∀ w, reflection w) → irreducible
  principal : irreducible → subquotient (ConjClasses.mk 1) (ConjClasses.mk 1) →
    v.spherical i z.s
  aux : ∀ p ∈ F, r.split p → (pair p).Auxiliary l
  residue : ∀ p, ∀ h : p ∈ F, ∀ e : r.split p,
    ∃ j : ℕ, ∃ n : ℕ, (n = 1 ∨ n = 3) ∧
      o.b.character z.symbol (o.b.σ^[j] (o.x p)) = n * (aux p h e).scale
  nine : ∀ p ∈ F, ¬r.split p → (pair p).Nine

theorem Constituent.remove (c : Constituent v z)
    (hm : Allowed (19*l)) (hz : o.Suitable z) (good : ∀ p ∈ F, outside q p)
    (ambient : ∀ p ∈ F, (c.pair p).ambient) (angular : (c.pair z.s).ambient)
    (hu : c.uniformizer = ConjClasses.mk 1) :
    v.fixed c.i ∧ ∀ p ∈ F, v.satake c.i p = r.target p := by
  obtain ⟨a,ha⟩ := c.lin.rigid (Or.inl rfl) hm.three
  have orient := c.untwist a ha
  have atS := (c.pair z.s).recover ((c.pair z.s).six c.atS c.generator)
    angular (orient z.s (Or.inr rfl))
  have flag := c.flag
  rw [atS,c.angular,hu] at flag
  have hs := c.principal (c.keys c.trivial) flag
  refine ⟨⟨c.compact,c.zero,fun p hp => ?_⟩,fun p hp => ?_⟩
  · by_cases h : p = z.s
    · rwa [h]
    · exact c.ordinary p ⟨hp,h⟩
  · have h : Endoscopy.ordinary q z.s p := ⟨good p hp,fun e => z.avoid (e ▸ hp)⟩
    rw [c.satake p h,← c.expected p h]
    apply (c.pair p).recover _ (ambient p hp) (orient p (Or.inl hp))
    by_cases e : r.split p
    · apply (c.pair p).six (c.aux p hp e)
      obtain ⟨j,n,_,he⟩ := c.residue p hp e
      intro zero
      rw [zero,mul_zero] at he
      exact hz.2.2.2.2 p hp e j he
    · exact (c.pair p).ninth (c.nine p hp e)

/-- Pullback on a nonzero value and passage to an irreducible
constituent, with the flag comparisons at the two sorts of places. -/
structure Pullback {D : Level} {A : D.Lists} (d : Level.Traces A) (k : A.j.I)
    (v : r.Spectrum) (z : o.Point) where
  cover : Cover
  select : ∀ c ∈ cover.S, ∀ y, cover.f (cover.π y * c) ≠ 0 →
    ∃ b : Constituent v z,
      (A.j.image k = D.prescribed → ∀ p ∈ F, (b.pair p).ambient) ∧
      ((∃ j, Trivial ((d.j.jac k).varying.u j)) → (b.pair z.s).ambient ∧ b.uniformizer = ConjClasses.mk 1)

end Endoscopy.Ray
