module

public import Adelic.Spectra

@[expose] public section
noncomputable section
namespace Adelic
open Finset
open scoped NumberField

/-- A permutation cannot strictly enlarge a finite locus. -/
theorem reflect {I : Type} [Finite I] (e : Equiv.Perm I) (P : I → Prop)
    (h : ∀ i, P i → P (e i)) (i : I) (hi : P (e i)) : P i := by
  let f : Subtype P → Subtype P := fun j => ⟨e j,h j j.property⟩
  have hf : Function.Injective f :=
    fun _ _ hj => Subtype.ext (e.injective (congrArg Subtype.val hj))
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective hf ⟨e i,hi⟩
  exact (show j.val = i from e.injective (congrArg Subtype.val hj)) ▸ j.property

variable {I Ω k k' : Type} [AddCommGroup Ω] [Field k] [Field k'] {q d M n B C ℓ : ℕ}

abbrev Eval (Ω k : Type) [AddCommGroup Ω] [Field k] := Multiplicative Ω →* kˣ

def wt (t : Eval Ω k) (a : Ω) : k := (t (Multiplicative.ofAdd a) : kˣ)

theorem wt_sum (t : Eval Ω k) (w : I → Ω) (s : Finset I) :
    (∏ i ∈ s, wt t (w i)) = wt t (∑ i ∈ s, w i) := by
  simp only [wt,ofAdd_sum,map_prod]
  exact (map_prod (Units.coeHom k) _ _).symm

def Separates (w : I → Ω) (t : Eval Ω k) :=
  ∀ i j, wt t (w i) = wt t (w j) → w i = w j

def Tests (w : I → Ω) (t : Eval Ω k) (B : ℕ) :=
  Separates w t ∧ ∀ s : Finset I, wt t (∑ i ∈ s, w i)^B = 1 → ∑ i ∈ s, w i = 0

namespace Spectrum
variable [Fintype I] [CharP k ℓ] (u : Spectrum I q d M)
  (r : 𝓞 u.E →+* k) (r' : 𝓞 u.E →+* k') {w : I → Ω} {t : Eval Ω k} {t' : Eval Ω k'}

/-- The labellings of the two spectra need not agree. -/
theorem transfer (hI : Fintype.card I ≤ n) (hq : 2 ≤ q)
    (hl : q^transferBound d n B C M < ℓ) (hqk : (q:k) ≠ 0) (hqk' : (q:k') ≠ 0)
    (e e' : Equiv.Perm I) (hv : ∀ i, u.value r (e i) = wt t (w i))
    (hv' : ∀ i, u.value r' (e' i) = wt t' (w i)) (ht : Tests w t' B) :
    Separates w t ∧ ∀ (s : Finset I) (c : ℤ), c.natAbs ≤ C →
      wt t (∑ i ∈ s, w i)^B = (q:k)^c → ∑ i ∈ s, w i = 0 := by
  classical
  let p := e.trans e'.symm
  have he : ∀ i, u.value r' (e i) = wt t' (w (p i)) := by
    intro i
    simpa only [p,Equiv.trans_apply,Equiv.apply_symm_apply] using hv' (p i)
  have eq : ∀ i j, wt t (w i) = wt t (w j) → w (p i) = w (p j) := by
    intro i j hij
    apply ht.1
    rw [← he,← he]
    exact u.equal r r' hq hl hqk (by rw [hv,hv,hij])
  have ext : ∀ (s : Finset I) (c : ℤ), c.natAbs ≤ C →
      wt t (∑ i ∈ s, w i)^B = (q:k)^c → ∑ i ∈ p.finsetCongr s, w i = 0 := by
    intro s c hc hh
    have hx : (∏ i ∈ e.finsetCongr s, u.value r i)^B = (q:k)^c := by
      simpa only [Equiv.finsetCongr_apply,prod_map,Equiv.toEmbedding_apply,hv,wt_sum] using hh
    have hy := (u.exterior r r' hI hq hl hqk hqk' _ hc hx).2
    apply ht.2
    rw [← wt_sum]
    simpa only [Equiv.finsetCongr_apply,prod_map,Equiv.toEmbedding_apply,he] using hy
  constructor
  · intro i j hij
    exact reflect (p.prodCongr p) (fun a => w a.1 = w a.2)
      (fun a ha => eq a.1 a.2 (congrArg (wt t) ha)) (i,j) (eq i j hij)
  · intro s c hc hh
    refine reflect p.finsetCongr (fun a => ∑ i ∈ a, w i = 0) ?_ s (ext s c hc hh)
    intro a ha
    apply ext a 0 (by simp)
    simp [ha,wt]

end Spectrum
end Adelic
