module

public import MockCoefficients.CoefficientOrbit
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveGalois

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Arithmetic

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open UpperHalfPlane ModularForm CongruenceSubgroup MatrixGroups LaurentSeries
open scoped Classical ModularForm
variable {N : ℕ} [NeZero N] {k : ℤ} {f g : ℍ → ℂ}

abbrev algs := algebraicClosure ℚ ℂ

theorem fixed_cusps (σ : ℂ ≃ₐ[algs] ℂ) (γ : SL(2, ℤ)) :
    Matches N σ.toRingEquiv γ γ := by
  have hc : 1 = cyc N σ.toRingEquiv := by
    apply cyc_unique
    intro z hz
    have ha : z ∈ algs :=
      mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow (NeZero.pos N)
        (by rw [hz]; exact isAlgebraic_one))
    have he : σ.toRingEquiv z = z := σ.commutes (⟨z,ha⟩ : algs)
    rw [he,Units.val_one]
    by_cases hn : N = 1
    · rw [hn,pow_one] at hz
      rw [hz,one_pow]
    rw [ZMod.val_one'' hn,pow_one]
  have hd : diag (1 : (ZMod N)ˣ) = 1 := by
    rw [diag,← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp
  rw [Matches,← hc,twist_eq,hd,mul_one,one_mul]

def rows (N : ℕ) (f : ℍ → ℂ) : ℤ → ℂ := fun n => (expansion N f).coeff n

structure Essential (N : ℕ) (k : ℤ) (f : ℍ → ℂ) : Prop where
  weak : Weak N k f
  fixed : Modular.InvAt k (Gamma1 N) f
  constant : ∀ γ : SL(2, ℤ), rows N (f ∣[k] γ) 0 = 0

theorem row_ext (hf : Weak N k f) (hg : Weak N k g) (h : rows N f = rows N g) : f = g := by
  apply hf.ext hg
  ext i
  exact congrFun h i

theorem row_add (hf : Weak N k f) (hg : Weak N k g) :
    rows N (f+g) = rows N f + rows N g := by
  funext i
  simp only [rows,(hf.has.add hg.has).eq,HahnSeries.coeff_add,Pi.add_apply]

theorem row_smul (hf : Weak N k f) (c : ℂ) :
    rows N (c • f) = c • rows N f := by
  funext i
  simp only [rows,(hf.has.smul c).eq,HahnSeries.coeff_smul,Pi.smul_apply]

theorem row_zero (N : ℕ) [NeZero N] : rows N 0 = 0 := by
  funext i
  simp [rows,(HasExpansion.zero (N := N)).eq]

theorem Essential.zero (N : ℕ) [NeZero N] (k : ℤ) : Essential N k 0 := by
  refine ⟨.zero,.zero,fun γ => ?_⟩
  rw [SlashAction.zero_slash,row_zero]
  rfl

theorem Essential.add (hf : Essential N k f) (hg : Essential N k g) : Essential N k (f+g) := by
  refine ⟨hf.weak.add hg.weak,hf.fixed.add hg.fixed,fun γ => ?_⟩
  rw [SlashAction.add_slash,row_add (hf.weak.slash γ) (hg.weak.slash γ),
    Pi.add_apply,hf.constant,hg.constant,zero_add]

theorem Essential.smul (hf : Essential N k f) (c : ℂ) : Essential N k (c • f) := by
  refine ⟨hf.weak.smul c,hf.fixed.smul c,fun γ => ?_⟩
  rw [SL_smul_slash,row_smul (hf.weak.slash γ),Pi.smul_apply,hf.constant,smul_zero]

theorem conjugate_row {σ : ℂ ≃ₐ[algs] ℂ} (h : Conjugates N σ.toRingEquiv k f g)
    (γ : SL(2, ℤ)) (i : ℤ) :
    σ (rows N (f ∣[k] γ) i) = rows N (g ∣[k] γ) i := by
  rw [rows,rows,← h.slash (fixed_cusps σ γ),auto_coeff]
  rfl

theorem Essential.transport (hf : Essential N k f) (σ : ℂ ≃ₐ[algs] ℂ) :
    ∃ g : ℍ → ℂ, Essential N k g ∧ rows N g = fun i => σ (rows N f i) := by
  obtain ⟨g,h⟩ := hf.weak.exists_conjugate σ.toRingEquiv
  refine ⟨g,⟨h.right,h.gamma1 hf.fixed,fun γ => ?_⟩,?_⟩
  · rw [← conjugate_row (σ := σ) h γ,hf.constant,map_zero]
  · funext i
    rw [rows,← h.infinity,auto_coeff]
    rfl

theorem Essential.all_algebraic (hf : Essential N k f) (ha : ∀ i, rows N f i ∈ algs)
    (γ : SL(2, ℤ)) (n : ℤ) : rows N (f ∣[k] γ) n ∈ algs := by
  apply (Fields.fixed_iff_mem algs _).mp
  intro σ
  obtain ⟨g,h⟩ := hf.weak.exists_conjugate σ.toRingEquiv
  have he : f = g := by
    apply row_ext hf.weak h.right
    funext i
    rw [rows,rows,← h.infinity,auto_coeff]
    exact ((Fields.fixed_iff_mem algs _).mpr (ha i) σ).symm
  exact (conjugate_row (σ := σ) h γ n).trans (by rw [he])

theorem Essential.realize (hf : Essential N k f) {x : ℤ → ℂ}
    (hx : x ∈ orbitSpace algs (rows N f)) :
    ∃ g : ℍ → ℂ, Essential N k g ∧ rows N g = x := by
  unfold orbitSpace at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨σ,rfl⟩ := hy
    exact hf.transport σ
  | zero => exact ⟨_,Essential.zero N k,row_zero N⟩
  | add x y _ _ ih jh =>
    obtain ⟨u,hu,rfl⟩ := ih
    obtain ⟨v,hv,rfl⟩ := jh
    exact ⟨_,hu.add hv,row_add hu.weak hv.weak⟩
  | smul c y _ ih =>
    obtain ⟨u,hu,rfl⟩ := ih
    exact ⟨_,hu.smul c,row_smul hu.weak c⟩

theorem Essential.finite (hf : Essential N k f) :
    FiniteDimensional ℂ (orbitSpace algs (rows N f)) :=
  finite_orbit algs _ hf.weak.small

end Arithmetic
end MockCoefficients
