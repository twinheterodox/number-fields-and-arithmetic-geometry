module

public import Endoscopy.Monomial

@[expose] public section
noncomputable section
namespace Endoscopy.Ray

variable {q l : ℕ} {r : Ray q} {F : Finset ℕ}
  {o : Orbits q l F r.split} {z : o.Point} {v : r.Spectrum} [Fact l.Prime]

structure System (v : r.Spectrum) (z : o.Point) where
  D : Level
  fixed : D.q = q
  varying : D.s = z.s
  lists : D.Lists
  d : Level.Traces lists
  table : Monomial D l
  compat : table.frob = r.frob
  sigma : ∀ p, Endoscopy.ordinary q z.s p →
    (table.power (r.frob p)).2.2 = (r.forms.symm (r.gal (r.frob p))).2
  fixedPart : ∀ p, Endoscopy.ordinary q z.s p →
    (table.power (r.frob p)).1 = (r.forms.symm (r.gal (r.frob p))).1
  compare : table.Ready → Level.Comparison d (19*l)
  pull : ∀ k, Level.relevant d.j k → Pullback d k v z

theorem System.uniform (s : System v z) (hm : Allowed (19*l))
    (hz : o.Suitable z) (good : ∀ p ∈ F, outside q p) :
    ∃ i, v.fixed i ∧ ∀ p ∈ F, v.satake i p = r.target p := by
  obtain ⟨k,hk,hq,hj⟩ := (Level.nonvanishing hm (s.compare s.table.ready)).2.2.2
  let t := s.pull k ⟨hk,hq⟩
  obtain ⟨c,hc,y,hy⟩ := t.cover.restrict
  obtain ⟨b,hb,he⟩ := t.select c hc y hy
  obtain ⟨ang,hu⟩ := he ((s.d.j.jac k).selected hj).2
  exact ⟨b.i,b.remove hm hz good (hb hk) ang hu⟩

/-- The same arithmetic quotient and the same spectrum for all
finite sets of primes. The Kummer inputs precede selection of s. -/
structure Variation (v : r.Spectrum) (l : ℕ) [Fact l.Prime] where
  orbits : ∀ F : Finset ℕ, (∀ p ∈ F, outside q p) → Orbits q l F r.split
  eigen : ∀ F good, (orbits F good).b.h = (q : ZMod l)
  kumm : ∀ F good, (orbits F good).Extension (fun s => r.gal (r.frob s) = 1)
  realization : ∀ F good, ∀ z : (orbits F good).Point,
    r.Image → r.gal (r.frob z.s) = 1 → (orbits F good).Suitable z → System v z

theorem allPrimes (m : Variation v l) (hm : Allowed (19*l)) : v.Matches := by
  apply v.single
  intro F h
  obtain ⟨point,hs,hp⟩ := (m.orbits F h).vary (m.kumm F h) hm
  exact (m.realization F h point r.image hs hp).uniform hm hp h

end Endoscopy.Ray
