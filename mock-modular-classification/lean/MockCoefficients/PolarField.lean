module

public import MockCoefficients.SparseCoefficients
public import MockCoefficients.BolObstruction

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

def polarField (k : ℤ) (f : ℍ → ℂ) : IntermediateField ℚ ℂ :=
  sInf {K : IntermediateField ℚ ℂ | algs ≤ K ∧ Polar K k f}

theorem polar_le {K : IntermediateField ℚ ℂ} (hk : algs ≤ K)
    (hp : Polar K k f) : polarField k f ≤ K := sInf_le ⟨hk,hp⟩

theorem le_polar (k : ℤ) (f : ℍ → ℂ) : algs ≤ polarField k f :=
  le_sInf fun _ h => h.1

theorem polar_congr (l : ℤ) (he : ∀ K : IntermediateField ℚ ℂ, algs ≤ K →
    (Polar K k f ↔ Polar K l g)) : polarField k f = polarField l g := by
  unfold polarField
  congr 1
  ext K
  exact and_congr_right (he K)

variable {M r w d : ℕ} {F G : ℂ → ℂ}
theorem field_bol (h : Maass M r F G) :
    polarField ((r+2:ℕ):ℤ) (restrictH (bol r F)) =
    polarField (-(r:ℤ)) (restrictH F) :=
  polar_congr _ fun K _ => h.polar K

theorem field_dilate (hm : 0 < M) :
    polarField k (restrictH (dilate M F)) = polarField k (restrictH F) := by
  rw [dilate_move hm]
  exact polar_congr _ fun _ hK => Coordinates.polar_iff hK _ _

theorem field_le_coefficients (h : Maass M r F G) (c : CuspData w d F G) :
    polarField (-(r:ℤ)) (restrictH F) ≤ generated algs (sequence w d r F G) :=
  polar_le le_sup_left (polar_inclusion h c)

theorem polar_over_field (h : Maass M r F G) :
    Polar (polarField (-(r:ℤ)) (restrictH F)) (-(r:ℤ)) (restrictH F) := by
  intro γ
  obtain ⟨d,hd⟩ := h.cusp γ
  have hc : CuspGrowth (↑(M:ℚ)) d r F G γ := by simpa using hd
  rw [hc.polar_iff h.toWithShadow]
  intro n hn
  apply IntermediateField.mem_sInf.mpr
  intro K hK
  exact (hc.polar_iff h.toWithShadow K).mp (hK.2 γ) n hn

theorem negative_orbit (h : Maass M r F G) :
    (Set.range fun γ : Change => restrictH F ∣[-(r:ℤ)] γ).Finite := by
  let : NeZero M := ⟨h.level.ne'⟩
  let Γ := CongruenceSubgroup.Gamma M
  refine (Set.finite_range (fun x : Change ⧸ Γ => restrictH F ∣[-(r:ℤ)] x.out⁻¹)).subset ?_
  rintro _ ⟨γ,rfl⟩
  let x : Change ⧸ Γ := QuotientGroup.mk γ⁻¹
  have hp : γ * x.out ∈ Γ := by
    simpa using (show (γ⁻¹)⁻¹ * x.out ∈ Γ from QuotientGroup.eq.mp (QuotientGroup.out_eq' x).symm)
  refine ⟨x,?_⟩
  have he : (restrictH F ∣[-(r:ℤ)] (γ*x.out)) ∣[-(r:ℤ)] x.out⁻¹ =
      restrictH F ∣[-(r:ℤ)] γ := by rw [← SlashAction.slash_mul]; simp
  rwa [h.invariant _ hp] at he

theorem finite_polar_generators (h : Maass M r F G) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℂ),
      polarField (-(r:ℤ)) (restrictH F) = generated algs p ∧
      ∀ K : IntermediateField ℚ ℂ, Polar K (-(r:ℤ)) (restrictH F) ↔ ∀ i, p i ∈ K := by
  let T := Set.range fun γ : Change => restrictH F ∣[-(r:ℤ)] γ
  let : Fintype T := (negative_orbit h).fintype
  choose γ hγ using fun x : T => x.property
  choose b hb using fun x : T => h.cusp (γ x)
  let p := fun i : (Σ x : T, Fin (b x)) =>
    atCoeff M (b i.1) r F G (γ i.1) i.2
  have he (K : IntermediateField ℚ ℂ) : Polar K (-(r:ℤ)) (restrictH F) ↔ ∀ i, p i ∈ K := by
    have hv (x : T) : Over K x.val ↔ ∀ n < b x, atCoeff M (b x) r F G (γ x) n ∈ K := by
      have hc : CuspGrowth (↑(M:ℚ)) (b x) r F G (γ x) := by simpa using hb x
      have hx := hc.polar_iff h.toWithShadow K
      have hg : restrictH F ∣[-(r:ℤ)] γ x = x.val := hγ x
      rw [hg] at hx
      simpa using hx
    constructor
    · rintro hp ⟨x,n⟩
      apply (hv x).mp _ n n.isLt
      rw [← hγ x]
      exact hp _
    · intro hp g
      exact (hv ⟨_,Set.mem_range_self g⟩).mpr (fun n hn => hp ⟨_,n,hn⟩)
  refine ⟨_,inferInstance,p,le_antisymm ?_ ?_,he⟩
  · exact polar_le le_sup_left ((he _).mpr (member_generated algs p))
  · exact generated_mono (le_polar _ _) ((he _).mp (polar_over_field h))

end Arithmetic
end MockCoefficients
