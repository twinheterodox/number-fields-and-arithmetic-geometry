module

public import MockCoefficients.Degree
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


open MvPolynomial
variable {σ ι : Type} {K : IntermediateField ℚ ℂ} {S : Set (σ → ℂ)}
  {f g : (σ → ℂ) → ℂ} {x : σ → ℂ}

/-- Every polynomial relation at the comparison point persists on this set. -/
def PreservesRelations (K : IntermediateField ℚ ℂ) (x : σ → ℂ) (S : Set (σ → ℂ)) : Prop :=
  ∀ p : MvPolynomial σ K, aeval x p = (0 : ℂ) → ∀ y ∈ S, aeval y p = (0 : ℂ)

/-- One quotient whose denominator is nonzero throughout the chosen set. -/
def Ratio (K : IntermediateField ℚ ℂ) (S : Set (σ → ℂ)) (f : (σ → ℂ) → ℂ) : Prop :=
  ∃ p q : MvPolynomial σ K, ∀ y ∈ S,
    aeval y q ≠ (0 : ℂ) ∧ f y = (aeval y p : ℂ) / aeval y q

theorem Ratio.coord (i : σ) : Ratio K S (fun y => y i) :=
  ⟨X i, 1, fun y _ => by simp⟩

theorem Ratio.const (c : K) : Ratio K S (fun _ => (c : ℂ)) :=
  ⟨C c, 1, fun y _ => by simp⟩

theorem Ratio.congr (hf : Ratio K S f) (h : ∀ y ∈ S, f y = g y) : Ratio K S g := by
  obtain ⟨p,q,hpq⟩ := hf
  exact ⟨p,q, fun y hy => ⟨(hpq y hy).1, (h y hy).symm.trans (hpq y hy).2⟩⟩

theorem Ratio.add (hf : Ratio K S f) (hg : Ratio K S g) :
    Ratio K S (fun y => f y + g y) := by
  obtain ⟨p,q,hpq⟩ := hf
  obtain ⟨r,s,hrs⟩ := hg
  refine ⟨p*s + q*r, q*s, fun y hy => ?_⟩
  obtain ⟨hq,hp⟩ := hpq y hy
  obtain ⟨hs,hr⟩ := hrs y hy
  simp only [map_mul, map_add, hp, hr]
  exact ⟨mul_ne_zero hq hs, div_add_div _ _ hq hs⟩

theorem Ratio.mul (hf : Ratio K S f) (hg : Ratio K S g) :
    Ratio K S (fun y => f y * g y) := by
  obtain ⟨p,q,hpq⟩ := hf
  obtain ⟨r,s,hrs⟩ := hg
  refine ⟨p*r, q*s, fun y hy => ?_⟩
  obtain ⟨hq,hp⟩ := hpq y hy
  obtain ⟨hs,hr⟩ := hrs y hy
  simp only [map_mul, hp, hr]
  exact ⟨mul_ne_zero hq hs, div_mul_div_comm _ _ _ _⟩

theorem Ratio.inv (hf : Ratio K S f) (h : ∀ y ∈ S, f y ≠ 0) :
    Ratio K S (fun y => (f y)⁻¹) := by
  obtain ⟨p,q,hpq⟩ := hf
  refine ⟨q,p, fun y hy => ?_⟩
  dsimp only
  rw [(hpq y hy).2, inv_div]
  exact ⟨fun he => h y hy (by rw [(hpq y hy).2, he, zero_div]), rfl⟩

theorem Ratio.neg (hf : Ratio K S f) : Ratio K S (fun y => -f y) := by
  exact ((Ratio.const (-1 : K)).mul hf).congr (fun y _ => by simp)

theorem Ratio.sub (hf : Ratio K S f) (hg : Ratio K S g) :
    Ratio K S (fun y => f y - g y) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem Ratio.div (hf : Ratio K S f) (hg : Ratio K S g) (h : ∀ y ∈ S, g y ≠ 0) :
    Ratio K S (fun y => f y / g y) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv h)

theorem Ratio.vanishes (hf : Ratio K S f) (hx : x ∈ S)
    (hr : PreservesRelations K x S) (h : f x = 0) : ∀ y ∈ S, f y = 0 := by
  obtain ⟨p,q,hpq⟩ := hf
  have hp : aeval x p = (0 : ℂ) := by
    rw [(hpq x hx).2, div_eq_iff (hpq x hx).1, zero_mul] at h
    exact h
  intro y hy
  rw [(hpq y hy).2, hr p hp y hy, zero_div]


theorem Ratio.adjoin {s : Set ℂ} (h : ∀ t ∈ s, Ratio K S (fun _ => t)) (c : ℂ)
    (hc : c ∈ IntermediateField.adjoin K s) : Ratio K S (fun _ => c) := by
  induction hc using IntermediateField.adjoin_induction K with
  | mem z hz => exact h z hz
  | algebraMap a => exact Ratio.const a
  | add _ _ _ _ ha hb => exact ha.add hb
  | mul _ _ _ _ ha hb => exact ha.mul hb
  | inv z _ hz =>
    by_cases hzero : z = 0
    · subst z
      simpa using (Ratio.const (S := S) (0 : K))
    exact hz.inv fun _ _ => hzero

variable {E : IntermediateField ℚ ℂ} {u : (σ → ℂ) → ι → ℂ}

theorem Ratio.polynomial (hc : ∀ c : E, Ratio K S (fun _ => (c : ℂ)))
    (hu : ∀ i, Ratio K S (fun y => u y i)) (p : MvPolynomial ι E) :
    Ratio K S (fun y => aeval (u y) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact hc a
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, aeval_X]; exact hp.mul (hu i)

/-- If every relation persists, coordinates which can be varied freely are
independent over any field represented by rational expressions fixed on the set. -/
theorem independent_of_motion (hx : x ∈ S) (hr : PreservesRelations K x S)
    (hc : ∀ c : E, Ratio K S (fun _ => (c : ℂ)))
    (hu : ∀ i, Ratio K S (fun y => u y i))
    (hm : ∀ t : ι → ℂ, ∃ y ∈ S, u y = t) : AlgebraicIndependent E (u x) := by
  apply algebraicIndependent_iff.mpr
  intro p hp
  have h := (Ratio.polynomial hc hu p).vanishes hx hr hp
  let _ : Infinite E := Infinite.of_injective (algebraMap ℚ E) (algebraMap ℚ E).injective
  apply MvPolynomial.funext
  intro t
  rw [map_zero, ← aeval_eq_eval t]
  apply (algebraMap E ℂ).injective
  obtain ⟨y,hy,he⟩ := hm (fun i => (t i : ℂ))
  have hz := h y hy
  rw [he] at hz
  rw [map_zero, MvPolynomial.map_aeval]
  exact hz

end MockCoefficients
