module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.FD
public import MockCoefficients.PrimeOperators

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Eigenforms
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
open Finset Filter UpperHalfPlane
open scoped Classical ComplexConjugate ModularForm Modular
variable {r M N : ℕ}

open OAI.NumberTheory.Transcendence.MixedTate
variable [NeZero N]

abbrev Good (N : ℕ) := {p : ℕ // p.Prime ∧ p.Coprime N}

def residualChar (r : ℕ) (ε : DirichletCharacter ℂ N) : Submodule ℂ (Forms r N) where
  carrier := {f | f ∈ residual r N ∧ Weight.HasCharacter r f ε}
  zero_mem' := ⟨Submodule.zero_mem _,fun γ _ => by
    change (0 : ℍ → ℂ) ∣[wt r] γ = _ • (0 : ℍ → ℂ)
    rw [SlashAction.zero_slash,smul_zero]⟩
  add_mem' := fun h g => ⟨(residual _ _).add_mem h.1 g.1,h.2.add g.2⟩
  smul_mem' := fun a _ h => ⟨(residual _ _).smul_mem a h.1,h.2.smul a⟩

theorem residual_eigen (h : residual r N ≠ ⊥) :
    ∃ f ∈ residual r N, f ≠ 0 ∧ ∃ ε : DirichletCharacter ℂ N,
      ∃ hχ : Weight.HasCharacter r f ε, ∀ p : Good N, ∃ z : ℂ,
        hχ.transform p.val = z • f := by
  have : FiniteDimensional ℂ (Forms r N) := Elliptic.finiteDim_CuspForm _ _
  obtain ⟨f,hf,hn,hf'⟩ := joint _ h (diamond r) residual_diamond
    (fun i j x _ => diamond_comm i j x)
  obtain ⟨χ,hχ⟩ := diamond_char f hn hf'
  have hn' : residualChar r χ ≠ ⊥ := by
    intro e
    have ht : f ∈ residualChar r χ := ⟨hf,hχ⟩
    rw [e,Submodule.mem_bot] at ht
    exact hn ht
  choose T hT using on_forms r N
  have hs (p : Good N) (g) (hg : g ∈ residualChar r χ) :
      T p.val g ∈ residualChar r χ := by
    rw [hT _ g χ hg.2]
    exact ⟨residual_hecke hg.1 hg.2 p.property.1 p.property.2,hg.2.transform_char _⟩
  have hc (p q : Good N) (g) (hg : g ∈ residualChar r χ) :
      T p.val (T q.val g) = T q.val (T p.val g) := by
    rw [hT _ g χ hg.2,hT _ g χ hg.2,hT _ _ χ (hg.2.transform_char _),
      hT _ _ χ (hg.2.transform_char _)]
    exact transform_comm hg.2 p.property.1 q.property.1
  obtain ⟨g,hg,hne,he⟩ := joint _ hn' (fun p : Good N => T p.val) hs hc
  exact ⟨g,hg.1,hne,χ,hg.2,fun p => by rw [← hT _ g χ hg.2]; exact he p⟩

theorem first_nonzero {f : Forms r N} (hn : f ≠ 0) (hf : IsNew r N f)
    {ε : DirichletCharacter ℂ N} (hχ : Weight.HasCharacter r f ε)
    (he : ∀ p : Good N, ∃ z : ℂ, hχ.transform p.val = z • f) :
    coeff f 1 ≠ 0 := by
  choose z hz using he
  let x (p : ℕ) := if h : p.Prime ∧ p.Coprime N then z ⟨p,h⟩ else 0
  intro h₁
  apply hn
  apply detect_new hf
  intro n hn' hc
  apply vanishing (x := x) (b := neb r ε) h₁ n hn'
  intro p hp hd
  have hg : p.Prime ∧ p.Coprime N := ⟨hp,hc.of_dvd_left hd⟩
  exact recurs_of_op (hasQ f) hp _ (by
    unfold x
    rw [dite_eq_left hg]
    exact congrArg (fun g : Forms r N => (g : ℍ → ℂ)) (hz ⟨p,hg⟩))

end Eigenforms
end MockCoefficients
