module

public import MockCoefficients.AlgebraicFamily

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Arithmetic

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open UpperHalfPlane ModularForm CongruenceSubgroup MatrixGroups LaurentSeries
open scoped Classical ModularForm
variable {N : ℕ} [NeZero N] {k : ℤ} {f g : ℍ → ℂ}

open Function
open scoped Manifold

def crop (N d : ℕ) (f : ℍ → ℂ) (z : ℍ) := q N z ^ d * f z

theorem q_series (N : ℕ) : HasExpansion N (q N) (HahnSeries.single 1 1) := by
  simpa only [zpow_one] using HasExpansion.single (N := N) 1

omit [NeZero N] in
theorem crop_series (hf : Expands N f) (d : ℕ) :
    HasExpansion N (crop N d f) (HahnSeries.single (d:ℤ) 1 * expansion N f) := by
  have h : HasExpansion N (fun z => q N z ^ d) (HahnSeries.single (d:ℤ) 1) := by
    simpa only [zpow_natCast] using HasExpansion.single (N := N) (d:ℤ)
  exact h.mul hf.has

theorem crop_period (hp : Period N f) (d : ℕ) : Period N (crop N d f) := by
  have hq : Period N (q N) := by
    apply UpperHalfPlane.periodic_comp_ofComplex
    intro u
    have hn : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
    simp only [q,coe_vadd,Periodic.qParam,Complex.ofReal_natCast,mul_add,add_div,
      mul_div_cancel_right₀ _ hn,Complex.exp_add,Complex.exp_two_pi_mul_I,one_mul]
  intro z
  exact congrArg₂ (· * ·) (congrArg (· ^ d) (hq z)) (hp z)

theorem crop_holo (hf : MDiff f) (N d : ℕ) : MDiff (crop N d f) := by
  have hq : MDiff (q N) :=
    Periodic.differentiable_qParam.mdifferentiable.comp mdifferentiable_coe
  exact (hq.pow d).mul hf

theorem crop_coeff (hf : Expands N f) (hp : Period N f) (hd : MDiff f)
    {d : ℕ} (hb : IsBoundedAtImInfty (crop N d f)) (n : ℕ) :
    (qExpansion N (crop N d f)).coeff n = rows N f ((n:ℤ)-d) := by
  have he := (hasExpansion_qExpansion (crop_period hp d) (crop_holo hd N d) hb).unique
    (crop_series hf d)
  rw [← coeff_coe_powerSeries,he,HahnSeries.coeff_single_mul,one_mul]
  rfl

theorem exists_crop (hf : Expands N f) :
    ∃ d, ∀ n ≥ d, IsBoundedAtImInfty (crop N n f) := by
  obtain ⟨d,hd⟩ := hf.mul_pow (q_series N).expands (tendsto_q_zero N)
  refine ⟨d,fun n hn => ?_⟩
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hn
  have hb : IsBoundedAtImInfty (q N ^ e) := ((tendsto_q_zero N).pow e).isBigO_one ℝ
  rw [show crop N (d+e) f = f * q N ^ d * q N ^ e by
    funext z; simp only [crop,Pi.mul_apply,Pi.pow_apply,pow_add]; ring]
  exact Filter.BoundedAtFilter.mul hd hb

theorem common_crop {ι : Type} [Fintype ι] {v : ι → ℍ → ℂ}
    (hv : ∀ i, Expands N (v i)) :
    ∃ d, ∀ i, IsBoundedAtImInfty (crop N d (v i)) := by
  choose d hd using fun i => exists_crop (hv i)
  exact ⟨Finset.univ.sup d,fun i => hd i _ (Finset.le_sup (f := d) (Finset.mem_univ i))⟩

theorem Essential.one (hf : Essential N k f) : Expands 1 f :=
  hf.weak.expands.slow.expands (period_of_gamma1 hf.fixed) hf.weak.holo

theorem Essential.one_row (hf : Essential N k f) (n : ℤ) :
    rows 1 f n = rows N f (N*n) :=
  (hf.one.has.expand_coeff N n).symm

theorem Essential.one_zero (hf : Essential N k f) : rows 1 f 0 = 0 := by
  rw [hf.one_row,mul_zero]
  simpa only [SlashAction.slash_one] using hf.constant 1

theorem Essential.common_denominator (hf : Essential N k f) :
    ∃ D : ℕ, 0 < D ∧ ∀ n : ℤ, rows 1 f n ∈ algs → IsIntegral ℤ ((D:ℂ) * rows 1 f n) := by
  obtain ⟨D,hD,h⟩ := hf.weak.small.algebraic
  refine ⟨D,hD,fun n => ?_⟩
  rw [hf.one_row]
  exact h _

end Arithmetic
end MockCoefficients
