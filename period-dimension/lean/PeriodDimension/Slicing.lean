module

public import PeriodDimension.Volumes

@[expose] public section
noncomputable section
namespace PeriodDimension
open MeasureTheory Set Filter Submodule

/-- Endpoints on a cylindrical decomposition. Empty intervals allow padding. -/
def cylinders : Prop := ∀ d (K : Set (Point d)), semi K → MeasurableSet K ∧
  ∃ (n : ℕ) (l u : (Fin d → ℝ) → Fin n → ℝ),
    semi {p : Point d | p.2 = ∑ i, (u p.1 i - l p.1 i)} ∧
    ∀ x, volume (Prod.mk x ⁻¹' K) < ⊤ →
      (∀ i, l x i ≤ u x i) ∧ Pairwise (Function.onFun Disjoint (fun i => Ioc (l x i) (u x i))) ∧
      Prod.mk x ⁻¹' K =ᵐ[volume] ⋃ i, Ioc (l x i) (u x i)

theorem slice (hc : cylinders) {d : ℕ} {z : ℂ} (hz : z ∈ volumes d) :
    ∃ h : (Fin d → ℝ) → ℝ, semi {p : Point d | p.2 = h p.1} ∧ Integrable h ∧
      z = ((∫ x, h x) : ℝ) := by
  obtain ⟨K,hK,hfin,rfl⟩ := hz
  obtain ⟨hm,n,l,u,hs,he⟩ := hc d K hK
  let v := fun x => volume (Prod.mk x ⁻¹' K)
  have mv : Measurable v := measurable_measure_prodMk_left hm
  have eq : volume K = ∫⁻ x, v x := by
    rw [Measure.volume_eq_prod,Measure.prod_apply hm]
  rw [eq] at hfin ⊢
  have ae := ae_lt_top mv hfin
  have line : (fun x => (v x).toReal) =ᵐ[volume] fun x => ∑ i, (u x i - l x i) := by
    filter_upwards [ae] with x hx
    obtain ⟨hle,hd,hc'⟩ := he x hx
    dsimp only [v]
    rw [measure_congr hc',measure_iUnion hd (fun _ => measurableSet_Ioc),tsum_fintype]
    simp only [Real.volume_Ioc]
    rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
    exact Finset.sum_congr rfl fun i _ => ENNReal.toReal_ofReal (sub_nonneg.mpr (hle i))
  refine ⟨_,hs,(integrable_toReal_of_lintegral_ne_top mv.aemeasurable hfin).congr line,?_⟩
  rw [← integral_toReal mv.aemeasurable ae,integral_congr_ae line]

/-- A local normal-crossings presentation of one resolved chain integral.
The orders are those along components meeting the compact closure. -/
structure Chart where
  dim : ℕ
  value : ℂ
  orders : Set ℤ

/-- Absolute integrability in an occupied orthant and the local monomial
times unit expression there. The other coordinates stay away from the divisor. -/
def orthant (k : ℕ) (e : ℤ) : Prop :=
  ∃ (b : ℝ) (D : Set (Fin k → ℝ)) (f : Point k → ℝ), 0 < b ∧ volume D ≠ 0 ∧
    Integrable f ((volume.restrict D).prod (volume.restrict (Ioo 0 b))) ∧
    ∀ y ∈ D, ∃ u : ℝ → ℝ, ContinuousOn u (Icc 0 b) ∧
      (∀ x ∈ Icc 0 b, u x ≠ 0) ∧ ∀ x ∈ Ioo (0 : ℝ) b, f (y,x) = u x * x ^ (e : ℝ)

theorem regular_order {k : ℕ} {e : ℤ} (h : orthant k e) : 0 ≤ e := by
  obtain ⟨b,D,f,hb,hd,hf,hl⟩ := h
  obtain ⟨y,hy,hg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hd hf.prod_right_ae
  obtain ⟨u,hu,hn,he⟩ := hl y hy
  obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hb.le) hu.abs
  let c := |u t|
  have hc : 0 < c := abs_pos.mpr (hn t ht)
  have hle (x : ℝ) (hx : x ∈ Ioo 0 b) : c * x ^ (e : ℝ) ≤ |f (y,x)| := by
    rw [he x hx,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hx.1 (e:ℝ))]
    exact mul_le_mul_of_nonneg_right (hmin (Ioo_subset_Icc_self hx))
      (Real.rpow_pos_of_pos hx.1 _).le
  have hp : IntegrableOn (fun x : ℝ => x ^ (e:ℝ)) (Ioo 0 b) := by
    apply (hg.norm.const_mul c⁻¹).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simp only [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hx.1 (e:ℝ))]
    exact (le_inv_mul_iff₀ hc).mpr (hle x hx)
  have hn := (intervalIntegral.integrableOn_Ioo_rpow_iff hb).mp hp
  have : (-1 : ℤ) < e := by exact_mod_cast hn
  omega

/-- Resolution of a semialgebraic graph, with pullback and comparison data
separated so that regularity is a conclusion of the argument. -/
structure Resolution (P : ℕ → Set ℂ) where
  charts : Set Chart
  pullback : ∀ d (h : (Fin d → ℝ) → ℝ), semi {p : Point d | p.2 = h p.1} →
    Integrable h → (((∫ x, h x) : ℝ) : ℂ) ∈ span A
      (Chart.value '' {C ∈ charts | C.dim ≤ d ∧ ∀ e ∈ C.orders, orthant (C.dim - 1) e})
  comparison : ∀ C ∈ charts, (∀ e ∈ C.orders, 0 ≤ e) →
    ∀ d, C.dim ≤ d → C.value ∈ span A (P d)

theorem volume_span {P : ℕ → Set ℂ} (hc : cylinders) (R : Resolution P) (d : ℕ) :
    volumes d ⊆ span A (P d) := by
  intro z hz
  obtain ⟨h,hs,hi,rfl⟩ := slice hc hz
  refine span_le.mpr ?_ (R.pullback d h hs hi)
  rintro _ ⟨C,⟨hm,hd,he⟩,rfl⟩
  exact R.comparison C hm (fun e h => regular_order (he e h)) d hd

end PeriodDimension
