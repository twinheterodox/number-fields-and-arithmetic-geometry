module

public import MockCoefficients.DeRhamKernel

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Arithmetic

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open UpperHalfPlane ModularForm CongruenceSubgroup MatrixGroups LaurentSeries
open scoped Classical ModularForm Modular Manifold
open Arcs
variable {N : ℕ} [NeZero N] {k : ℤ} {f g : ℍ → ℂ}


open Jet Coordinates
variable {r : ℕ} {K : IntermediateField ℚ ℂ} {ι : Type}

theorem Essential.kernel_transport (hf : Essential N ((r+2:ℕ):ℤ) f)
    (hg : Essential N ((r+2:ℕ):ℤ) g) (σ : ℂ ≃+* ℂ)
    (he : ∀ i, rows N g i = σ (rows N f i))
    (hz : classAt (Gamma1 N) r f = 0) : classAt (Gamma1 N) r g = 0 := by
  obtain ⟨p,hp,hi,hr⟩ := hf.kernel.mp hz
  obtain ⟨q,hq⟩ := hp.exists_conjugate σ
  refine hg.kernel.mpr ⟨q,hq.right,hq.gamma1 hi,fun i => ?_⟩
  rw [he,hr,map_mul,map_pow,map_div₀,map_intCast,map_natCast,
    rows,rows,← hq.infinity,auto_coeff]

variable [Fintype ι] {v : ι → ℍ → ℂ}

theorem Essential.relation (hf : Essential N ((r+2:ℕ):ℤ) f)
    (hv : ∀ i, Essential N ((r+2:ℕ):ℤ) (v i)) (a : ι → ℂ) :
    Essential N ((r+2:ℕ):ℤ) (f - ∑ i, a i • v i) ∧
    rows N (f - ∑ i, a i • v i) = rows N f - ∑ i, a i • rows N (v i) := by
  obtain ⟨ha,he⟩ := Essential.combination hv a Finset.univ
  constructor
  · simpa only [neg_one_smul,sub_eq_add_neg] using hf.add (ha.smul (-1))
  · funext j
    rw [← he,rows,(hf.weak.has.sub ha.weak.has).eq,HahnSeries.coeff_sub]
    rfl

/-- Descent of coordinates modulo Bol derivatives. This uses the
Galois-stable Laurent criterion for exactness, with no action on
analytic periods assumed. -/
theorem Essential.descend_class (hf : Essential N ((r+2:ℕ):ℤ) f)
    (hv : ∀ i, Essential N ((r+2:ℕ):ℤ) (v i))
    (hK : ∀ n, rows N f n ∈ K) (hV : ∀ i n, rows N (v i) n ∈ K)
    (hli : LinearIndependent ℂ (fun i => classAt (Gamma1 N) r (v i)))
    {a : ι → ℂ} (ha : classAt (Gamma1 N) r f = ∑ i, a i • classAt (Gamma1 N) r (v i)) :
    ∀ i, a i ∈ K := by
  intro i
  apply (Fields.fixed_iff_mem K _).mp
  intro σ
  obtain ⟨hp,hp'⟩ := hf.relation hv a
  obtain ⟨hq,hq'⟩ := hf.relation hv (fun j => σ (a j))
  have ht : classAt (Gamma1 N) r (f - ∑ j, σ (a j) • v j) = 0 := by
    apply hp.kernel_transport hq σ.toRingEquiv
    · intro n
      rw [hp',hq']
      simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
        AlgEquiv.coe_toRingEquiv,map_sub,map_sum,map_mul,
        (Fields.fixed_iff_mem K _).mpr (hK n) σ,
        (show ∀ j, σ (rows N (v j) n) = rows N (v j) n from
          fun j => (Fields.fixed_iff_mem K _).mpr (hV j n) σ)]
    · simp only [map_sub,map_sum,map_smul,ha,sub_self]
  simp only [map_sub,map_sum,map_smul,ha,sub_eq_zero] at ht
  have he : ∑ j, (σ (a j) - a j) • classAt (Gamma1 N) r (v j) = 0 := by
    simp only [sub_smul,Finset.sum_sub_distrib,ht,sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ he i)

end Arithmetic
end MockCoefficients
