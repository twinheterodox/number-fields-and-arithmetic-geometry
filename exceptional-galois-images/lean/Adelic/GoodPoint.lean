module

public import Adelic.Splitting

@[expose] public section
noncomputable section
namespace Adelic
open Signed
open scoped NumberField

/-- The map to the compactification. The kernel is a subquotient
of lower-weight boundary cohomology. Before twisting, the projective
cohomology has integral eigenvalues. -/
structure Compactification {q b : ℕ} (U : Fibre q b) where
  V : Type
  W : Type
  inclusion : V → W
  e : Qbar →+* ℂ
  boundary : ¬Function.Injective inclusion → ∃ i, ‖e (U.a i)‖ < 1
  projective : Function.Injective inclusion → ∀ i, IsIntegral ℤ ((q:Qbar)^b * U.a i)

variable {q b m : ℕ} {k : Kind} {c : ℕ → ℚ} {U : Fibre q b}

theorem Compactification.integral (P : Compactification U) {x : Qbar} (hx : x ∈ U.values) :
    IsIntegral ℤ ((q:Qbar)^b * x) := by
  obtain ⟨i,rfl⟩ := U.member hx
  exact P.projective (U.injects P.inclusion P.e P.boundary) i

theorem extend_scale {a d : ℕ} {x : Qbar} (h : IsIntegral ℤ ((q:Qbar)^a * x)) (hd : a ≤ d) :
    IsIntegral ℤ ((q:Qbar)^d * x) := by
  rw [← Nat.sub_add_cancel hd,pow_add,mul_assoc]
  exact ((isIntegral_natCast q).pow _).mul h

structure GoodPoint (k : Kind) (q b m : ℕ) (c : ℕ → ℚ) where
  faithful : Fibre q b
  project : Compactification faithful
  counts : CountsAt faithful m c
  adj : Slots k → Qbar
  decomposition : Decomposes k faithful.values (listValues adj)

namespace GoodPoint
variable (P P' : GoodPoint k q b m c)

theorem conj (hm : 0 < m) (σ : GQ) :
    (listValues P.adj).map σ = listValues P'.adj := by
  have h := P.decomposition.map σ
  rw [P.counts.unique P'.counts hm] at h
  exact h.unique P'.decomposition

theorem same (hm : 0 < m) : listValues P.adj = listValues P'.adj := by
  have h := P.conj P' hm 1
  change (listValues P.adj).map id = _ at h
  rwa [Multiset.map_id] at h

theorem pair (i : Slots k) : P.adj i ∈ P.faithful.values ∨
    ∃ x ∈ P.faithful.values, ∃ y ∈ P.faithful.values, x*y = P.adj i :=
  P.decomposition.pair (Multiset.mem_map.mpr ⟨i,by simp,rfl⟩)

theorem integral (hb : 2*b ≤ 58) (i : Slots k) : IsIntegral ℤ ((q:Qbar)^58 * P.adj i) := by
  rcases P.pair i with h|⟨x,hx,y,hy,he⟩
  · exact extend_scale (P.project.integral h) (by omega)
  rw [← he]
  apply extend_scale (a := b+b) _ (by omega)
  rw [pow_add,mul_mul_mul_comm]
  exact (P.project.integral hx).mul (P.project.integral hy)

theorem pure (i : Slots k) (e : Qbar →+* ℂ) : ‖e (P.adj i)‖ = 1 := by
  rcases P.pair i with h|⟨x,hx,y,hy,he⟩
  · exact P.faithful.weight h e
  rw [← he,map_mul,norm_mul,P.faithful.weight hx,P.faithful.weight hy,one_mul]

/-- Matching characteristic polynomials after integral reduction. -/
def Reduces {K : Type} [Field K] (s : Multiset K) :=
  ∃ (r : 𝓞 Qbar →+* K) (z : Slots k → K), s = listValues z ∧
    ∀ i (a : 𝓞 Qbar), (a:Qbar) = (q:Qbar)^58 * P.adj i → z i = r a / (q:K)^58

theorem compare {K : Type} [Field K] {s : Multiset K} (hr : P'.Reduces s) (hm : 0 < m)
    {M : ℕ} (u : Spectrum (Slots k) q 58 M) (j : 𝓞 u.E →+* 𝓞 Qbar)
    (hj : ∀ i, (j (u.a i) : Qbar) = (q:Qbar)^58 * P.adj i) :
    ∃ r : 𝓞 u.E →+* K, s = listValues (u.value r) := by
  obtain ⟨r,z,rfl,hz⟩ := hr
  obtain ⟨e,he⟩ := relabel _ _ (P.same P' hm)
  refine ⟨r.comp j,?_⟩
  have h : (fun i => z (e i)) = u.value (r.comp j) := funext fun i =>
    hz (e i) (j (u.a i)) (by rw [he,hj])
  rw [← h,listValues,listValues]
  change _ = Multiset.map (z ∘ e) Finset.univ.val
  rw [← Multiset.map_map]
  congr 1
  exact congrArg Finset.val (Finset.map_univ_equiv e).symm

end GoodPoint

namespace Tower
variable {L : ℕ} {w : Weights} {T : Tower L} (Z : ∀ v, RootData w v (T.F v))
  (G : ℕ → Prop) (Fr : ℚ → ℕ → GQ → Prop)

def PointData :=
  ∀ x, Valid x → ∀ q, q.Prime → G q → ∀ σ, Fr x q σ → ∀ k,
    ∃ b m c, 2*b ≤ 58 ∧ 0 < m ∧ ∀ v : Above L, v.val.kind = k → q ≠ v.val.p →
      ∃ P : GoodPoint k q b m c, P.Reduces ((Z v).eig (T.residual x v σ))

theorem compatible (h : PointData Z G Fr) : Compatible Z G Fr 58 (Nat.factorial 248) := by
  intro x hx q hq hg σ hσ k
  obtain ⟨b,m,c,hb,hm,hu⟩ := h x hx q hq hg σ hσ k
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (L+q+1)
  obtain ⟨P,_⟩ := hu (atPrime L p hpr (by omega) k) rfl (show q ≠ p by omega)
  obtain ⟨u,j,hj⟩ := makeSpectrum (x := P.adj) (P.conj P hm)
    (Nat.factorial_le (slot_bound k)) (P.integral hb) P.pure
  refine ⟨u,fun v hv hn => ?_⟩
  obtain ⟨P',hr⟩ := hu v hv hn
  exact P.compare P' hr hm u j hj

end Tower
end Adelic
