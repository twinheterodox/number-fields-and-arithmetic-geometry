module
public import PrimeBandsDefinitions

@[expose] public section
noncomputable section
namespace PrimeBands
open MeasureTheory Real Set

lemma prime_info {M p : ℕ} (hp : p ∈ primes M) :
    p.Prime ∧ 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ M := by
  obtain ⟨h,g⟩ := Finset.mem_filter.mp hp
  exact ⟨g, by exact_mod_cast g.two_le, by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp h)⟩

lemma log_half {p : ℝ} (hp : 2 ≤ p) : 1/2 ≤ log p := by
  have h := one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
  linarith [log_le_log (by norm_num) hp]

lemma rad {M : ℕ} (hM : 2 ≤ M) :
    0 < radius M ∧ radius M ≤ 1/8 ∧ (M:ℝ) * radius M = 1/4 := by
  have hm : (2:ℝ) ≤ M := by exact_mod_cast hM
  have mp : (0:ℝ) < M := by linarith
  unfold radius
  exact ⟨by positivity, by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith,
    by field_simp⟩

/- Each pair of endpoints moves inside a single band. -/
private def band (M p : ℕ) := Ioc (log p - radius M) (log p + radius M)

lemma spacing {M p r : ℕ} (hp : p ∈ primes M) (hr : r ∈ primes M)
    (h : p < r) : log p + radius M ≤ log r - radius M := by
  have pp : (0:ℝ) < p := by linarith [(prime_info hp).2.1]
  have rp : (0:ℝ) < r := by linarith [(prime_info hr).2.1]
  have hh : (p:ℝ)+1 ≤ r := by exact_mod_cast h
  have hl := log_le_sub_one_of_pos (div_pos pp rp)
  rw [log_div pp.ne' rp.ne'] at hl
  have hm : 2 ≤ M := le_trans (prime_info hr).1.two_le
    (by exact_mod_cast (prime_info hr).2.2)
  obtain ⟨ha,_,hb⟩ := rad hm
  have hx : (p:ℝ) / r ≤ 1 - 2 * radius M := by
    rw [div_le_iff₀ rp]
    nlinarith [mul_le_mul_of_nonneg_right (prime_info hr).2.2 ha.le]
  linarith

private lemma endpoints {a x : ℝ} (ha : 0 < a) (f : ℝ → ℝ)
    (hf : IntegrableOn f (Ioc (x-a) (x+a))) (hn : ∀ y, 0 ≤ f y) :
    IntegrableOn (fun v => f (x+v) + f (x-v)) (Ioc (a/2) a) ∧
    (∫ v in Ioc (a/2) a, f (x+v) + f (x-v)) ≤ 2 * ∫ y in Ioc (x-a) (x+a), f y := by
  have h : a/2 ≤ a := by linarith
  have hl : x-a ≤ x-a/2 := by linarith
  have hr : x+a/2 ≤ x+a := by linarith
  have sl := Ioc_subset_Ioc (le_refl (x-a)) (show x-a/2 ≤ x+a by linarith)
  have sr := Ioc_subset_Ioc (show x-a ≤ x+a/2 by linarith) (le_refl (x+a))
  have ir := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mpr
    (hf.mono_set sr)).comp_add_left x
  have il := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hl).mpr
    (hf.mono_set sl)).comp_sub_left x
  simp only [add_sub_cancel_left] at ir
  simp only [sub_sub_cancel] at il
  have ir' := ir.1
  have il' := il.2
  refine ⟨ir'.add il', ?_⟩
  rw [integral_add ir' il', ← intervalIntegral.integral_of_le h,
    ← intervalIntegral.integral_of_le h, intervalIntegral.integral_comp_add_left f,
    intervalIntegral.integral_comp_sub_left f, intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_of_le hl, two_mul]
  exact add_le_add (setIntegral_mono_set hf (Filter.Eventually.of_forall hn)
    (Filter.Eventually.of_forall sr)) (setIntegral_mono_set hf
    (Filter.Eventually.of_forall hn) (Filter.Eventually.of_forall sl))

/- On the upper third of a block the disjoint bands fit in one window. -/
private lemma block {M m : ℕ} {B : ℝ} {d : ℝ → ℝ} (hM : 2 ≤ M)
    (hw : Window M d B) (hm : m ∈ primes M) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p ∈ primes M ∧ (m:ℝ)*2/3 < p ∧ p ≤ m) :
    (∑ p ∈ S, ∫ t in band M p, d t ^ 2) ≤ B := by
  obtain ⟨ha,hb,_⟩ := rad hM
  obtain ⟨_,hm2,hmu⟩ := prime_info hm
  let a := max 0 (log m - 1/2 - radius M)
  let b := log m + radius M
  have hi : b ≤ log M + radius M :=
    add_le_add_left (log_le_log (by linarith) hmu) _
  have len : b-a ≤ 1 := by
    unfold a b
    linarith [le_max_right (0:ℝ) (log m - 1/2 - radius M)]
  obtain ⟨hf,hf'⟩ := hw a b (le_max_left ..) hi len
  have sub : ∀ p ∈ S, band M p ⊆ Ioc a b := by
    intro p h
    obtain ⟨hp,lo,up⟩ := hs p h
    have hp2 := (prime_info hp).2.1
    have pp : (0:ℝ) < p := by linarith
    have mm : (0:ℝ) < m := by linarith
    have hlog := log_le_sub_one_of_pos (div_pos mm pp)
    rw [log_div mm.ne' pp.ne'] at hlog
    have hx : (m:ℝ)/p ≤ 3/2 := (div_le_iff₀ pp).mpr (by linarith)
    apply Ioc_subset_Ioc
    · exact max_le (by linarith [log_half hp2]) (by linarith)
    · exact add_le_add_left (log_le_log pp (by exact_mod_cast up)) _
  have disj : Set.Pairwise (↑S) (fun p r => Disjoint (band M p) (band M r)) := by
    intro p hp r hr h
    rw [band, band, Ioc_disjoint_Ioc]
    rcases lt_or_gt_of_ne h with h|h
    · exact (min_le_left _ _).trans ((spacing (hs p hp).1 (hs r hr).1 h).trans (le_max_right _ _))
    · exact (min_le_right _ _).trans ((spacing (hs r hr).1 (hs p hp).1 h).trans (le_max_left _ _))
  rw [← integral_biUnion_finset S (s := band M) (fun _ _ => measurableSet_Ioc) disj
    (fun p h => hf.mono_set (sub p h))]
  exact (setIntegral_mono_set hf (Filter.Eventually.of_forall fun t => sq_nonneg (d t))
    (Filter.Eventually.of_forall (iUnion₂_subset sub))).trans hf'

private lemma band_int {M p : ℕ} {B : ℝ} {d : ℝ → ℝ} (hM : 2 ≤ M)
    (hw : Window M d B) (hp : p ∈ primes M) :
    IntegrableOn (fun t => d t ^ 2) (band M p) := by
  obtain ⟨_,ht,hu⟩ := prime_info hp
  have hb := (rad hM).2.1
  exact (hw _ _ (by linarith [log_half ht])
    (add_le_add_left (log_le_log (by linarith) hu) _) (by linarith)).1

private lemma band_nn (M p : ℕ) (d : ℝ → ℝ) : 0 ≤ ∫ t in band M p, d t ^ 2 :=
  integral_nonneg fun t => sq_nonneg (d t)

/- Remove the top third by size, then repeat on the smaller primes.
The resulting geometric series is bounded by three times its first term. -/
private lemma weighted_blocks {M : ℕ} {B : ℝ} {d : ℝ → ℝ} (hM : 2 ≤ M)
    (hB : 0 ≤ B) (hw : Window M d B) (S : Finset ℕ) (x : ℝ)
    (hx : 0 ≤ x) (hs : ∀ p ∈ S, p ∈ primes M ∧ (p:ℝ) ≤ x) :
    (∑ p ∈ S, (p:ℝ) * ∫ t in band M p, d t ^ 2) ≤ 3*x*B := by
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    by_cases hem : S.Nonempty
    · let m := S.max' hem
      have hm : m ∈ S := S.max'_mem hem
      have mm : (0:ℝ) < m := by linarith [(prime_info (hs m hm).1).2.1]
      let low := fun p : ℕ => (p:ℝ) ≤ (m:ℝ)*2/3
      let high := S.filter (fun p => ¬ low p)
      have upper : ∀ p ∈ high, p ∈ primes M ∧ (m:ℝ)*2/3 < p ∧ p ≤ m := by
        intro p h
        obtain ⟨h,h'⟩ := Finset.mem_filter.mp h
        exact ⟨(hs p h).1, lt_of_not_ge h', S.le_max' p h⟩
      have hu : (∑ p ∈ high, (p:ℝ) * ∫ t in band M p, d t ^ 2) ≤ (m:ℝ)*B := by
        apply le_trans _ (mul_le_mul_of_nonneg_left (block hM hw (hs m hm).1 high upper) mm.le)
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun p h => mul_le_mul_of_nonneg_right
          (by exact_mod_cast (upper p h).2.2) (band_nn M p d)
      have sub : S.filter low ⊂ S := Finset.filter_ssubset.mpr
        ⟨m,hm,by unfold low; linarith⟩
      have hl := ih _ sub ((m:ℝ)*2/3) (by positivity) (fun p h =>
        ⟨(hs p (Finset.mem_filter.mp h).1).1, (Finset.mem_filter.mp h).2⟩)
      rw [← Finset.sum_filter_add_sum_filter_not S low]
      exact (add_le_add hl hu).trans (by nlinarith [(hs m hm).2])
    · rw [Finset.not_nonempty_iff_eq_empty.mp hem, Finset.sum_empty]
      positivity

/- Retain the logarithmic denominator even when the cutoff grows. -/
private lemma prime_weight {p m : ℝ} (hp : 2 ≤ p) (hm : p ≤ m) :
    (p / log p)^2 ≤ 16 * m / (log m)^2 * p := by
  have hp' : 0 < p := by linarith
  have hm' : 0 < m := hp'.trans_le hm
  have lp := log_half hp
  have lm := log_half (hp.trans hm)
  have pp : 0 < log p := by linarith
  have mp : 0 < log m := by linarith
  have hs : 1 ≤ √(m/p) := by
    simpa using sqrt_le_sqrt ((one_le_div hp').mpr hm)
  have hu := log_le_sub_one_of_pos (sqrt_pos.2 (div_pos hm' hp'))
  rw [log_sqrt (by positivity), log_div hm'.ne' hp'.ne'] at hu
  have h : log m ≤ 4 * log p * √(m/p) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr lp) (sub_nonneg.mpr hs)]
  have h2 := pow_le_pow_left₀ mp.le h 2
  rw [mul_pow, sq_sqrt (by positivity)] at h2
  field_simp at h2 ⊢
  nlinarith

-- Target
/-- Weighted integral on the entire range of widths for one curve and one sign. -/
theorem weighted_budget {M : ℕ} {B : ℝ} {d : ℝ → ℝ} (hM : 2 ≤ M)
    (hB : 0 ≤ B) (hw : Window M d B) :
    IntegrableOn (energy M d) (widths M) ∧
    (∫ v in widths M, energy M d v) ≤ 96 * ((M:ℝ) / log M)^2 * B := by
  let f := fun (p : ℕ) (v : ℝ) =>
    ((p : ℝ) / log p)^2 * (d (log p + v)^2 + d (log p - v)^2)
  have hi : ∀ p ∈ primes M, IntegrableOn (f p) (widths M) := by
    intro p hp
    exact (endpoints (rad hM).1 (fun t => d t ^ 2) (band_int hM hw hp)
      (fun t => sq_nonneg (d t))).1.const_mul _
  refine ⟨integrable_finsetSum (primes M) hi, ?_⟩
  unfold energy
  rw [integral_finsetSum (primes M) hi]
  let k := 16 * (M:ℝ) / (log M)^2
  have hk : 0 ≤ k := by unfold k; positivity
  calc
    _ ≤ (2*k) * ∑ p ∈ primes M, (p:ℝ) * ∫ t in band M p, d t ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      unfold f
      rw [integral_const_mul]
      have hv := (endpoints (rad hM).1 (fun t => d t ^ 2) (band_int hM hw hp)
        (fun t => sq_nonneg (d t))).2
      have hw' : ((p:ℝ) / log p)^2 ≤ k*p := prime_weight (prime_info hp).2.1 (prime_info hp).2.2
      apply (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans
      apply (mul_le_mul_of_nonneg_right hw' (mul_nonneg (by norm_num) (band_nn M p d))).trans
      exact le_of_eq (by ring)
    _ ≤ (2*k) * (3*(M:ℝ)*B) := mul_le_mul_of_nonneg_left
      (weighted_blocks hM hB hw _ _ (Nat.cast_nonneg M) fun _ h =>
        ⟨h,(prime_info h).2.2⟩) (by positivity)
    _ = _ := by unfold k; ring

/- The same averaging argument will choose an offset and a width. -/
private lemma sum_cost {ι : Type} [Fintype ι] {a b K : ℝ} (f : ι → ℝ → ℝ)
    (h : ∀ i, IntegrableOn (f i) (Ioc a b) ∧ (∫ t in Ioc a b, f i t) ≤ K) :
    IntegrableOn (fun t => ∑ i, f i t) (Ioc a b) ∧
    (∫ t in Ioc a b, ∑ i, f i t) ≤ (Fintype.card ι : ℝ) * K := by
  have hi : ∀ i ∈ Finset.univ, IntegrableOn (f i) (Ioc a b) := fun i _ => (h i).1
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  simpa using Finset.sum_le_card_nsmul Finset.univ
    (fun i => ∫ t in Ioc a b, f i t) K (fun i _ => (h i).2)

private lemma select_many {a b K δ ρ : ℝ} (Q : Finset ℕ) (g : ℕ → ℝ → ℝ)
    (good : ℕ → ℝ → Prop) (hab : a < b) (hd : 0 < δ)
    (limit : K ≤ (b-a) * ρ * δ^2)
    (hn : ∀ q t, 0 ≤ g q t)
    (hi : ∀ q ∈ Q, IntegrableOn (g q) (Ioc a b) ∧ (∫ t in Ioc a b, g q t) ≤ K)
    (ok : ∀ q ∈ Q, ∀ t ∈ Ioc a b, g q t ≤ δ^2 → good q t) :
    (∃ t ∈ Ioc a b, ∃ R ⊆ Q, (1-ρ) * (Q.card : ℝ) ≤ R.card ∧ ∀ q ∈ R, good q t) ∧
    ∀ q ∈ Q, volume {t ∈ Ioc a b | ¬ good q t} ≤ ENNReal.ofReal ((b-a) * ρ) := by
  classical
  have dp : 0 < δ^2 := by positivity
  constructor
  · have hInt : ∀ q ∈ Q, IntegrableOn (g q) (Ioc a b) := fun q h => (hi q h).1
    have hnz : volume (Ioc a b) ≠ 0 := by
      rw [Real.volume_Ioc]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
    obtain ⟨t,ht,ht'⟩ := exists_le_setAverage hnz
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (integrable_finsetSum _ hInt)
    rw [setAverage_eq, smul_eq_mul, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hab.le),
      integral_finsetSum Q hInt] at ht'
    have small : ∑ q ∈ Q, g q t ≤ (Q.card:ℝ) * ρ * δ^2 := by
      apply ht'.trans
      rw [inv_mul_le_iff₀ (sub_pos.mpr hab)]
      have hu := Finset.sum_le_card_nsmul Q (fun q => ∫ v in Ioc a b, g q v)
        K (fun q h => (hi q h).2)
      rw [nsmul_eq_mul] at hu
      exact hu.trans ((mul_le_mul_of_nonneg_left limit (Nat.cast_nonneg _)).trans (le_of_eq (by ring)))
    let pass := fun q => g q t ≤ δ^2
    refine ⟨t,ht,Q.filter pass,Finset.filter_subset _ _,?_,fun q h =>
      ok q (Finset.mem_filter.mp h).1 t ht (Finset.mem_filter.mp h).2⟩
    let bad := Q.filter (fun q => ¬ pass q)
    have loss : (bad.card:ℝ) * δ^2 ≤ (Q.card:ℝ) * ρ * δ^2 := by
      apply le_trans _ small
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset (fun q => ¬ pass q) Q) (fun q _ _ => hn q t))
      exact Finset.sum_le_sum fun _ h => (lt_of_not_ge (Finset.mem_filter.mp h).2).le
    have hc : ((Q.filter pass).card:ℝ) + bad.card = Q.card := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := Q) pass
    linarith [(mul_le_mul_iff_left₀ dp).mp loss]
  · intro q hq
    let bad := {t ∈ Ioc a b | ¬ good q t}
    have hi' : Integrable (g q) (volume.restrict (Ioc a b)) := (hi q hq).1
    have hu := (hi'.const_mul (δ^2)⁻¹).measure_le_integral
      (Filter.Eventually.of_forall fun t => mul_nonneg (by positivity) (hn q t)) (s := bad)
      (by
        intro t ht
        rw [le_inv_mul_iff₀ dp, mul_one]
        exact (lt_of_not_ge (mt (ok q hq t ht.1) ht.2)).le)
    rw [Measure.restrict_apply' measurableSet_Ioc, inter_eq_self_of_subset_left
      (show bad ⊆ Ioc a b from fun _ h => h.1), integral_const_mul] at hu
    apply hu.trans
    apply ENNReal.ofReal_le_ofReal
    rw [inv_mul_le_iff₀ dp, mul_comm (δ^2)]
    exact (hi q hq).2.trans limit

private lemma near_origin (E : Data) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/4) :
    |profile E t - (log (1/t) - E.constant)| ≤ t := by
  have hf : ⌊exp t⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (exp_pos _).le, Nat.cast_one, one_add_one_eq_two]
    exact ⟨one_le_exp_iff.mpr ht.le, (lt_log_iff_exp_lt (by norm_num)).mp
      (by linarith [log_half (p := 2) le_rfl])⟩
  have he : 0 < 1 - exp (-t) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have h1 := log_le_log he (show 1 - exp (-t) ≤ t by linarith [add_one_le_exp (-t)])
  have h2 := log_le_log (mul_pos ht (exp_pos (-t))) (show t * exp (-t) ≤ 1 - exp (-t) by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp t) (exp_pos (-t)).le
    rw [← exp_add, add_neg_cancel, exp_zero] at h
    linarith)
  rw [log_mul ht.ne' (exp_pos _).ne', log_exp] at h2
  rw [profile, hf, E.start, log_div one_ne_zero ht.ne', log_one, abs_le]
  constructor <;> linarith

-- Target
/-- The same offset reads both sides of the singularity for many centers. -/
theorem common_offsets {n : ℕ} (C : Fin n → Data) (Q : Finset ℕ) {h B δ ρ : ℝ}
    (hh : 0 < h) (hs : 2*h ≤ 1/4) (hd : 0 < δ)
    (cost : 2 * n * B ≤ h * ρ * δ^2)
    (bound : ∀ q ∈ Q, ∀ i s,
      IntegrableOn (fun t => residual (C i) q s t ^ 2) (Ioc h (2*h)) ∧
      (∫ t in Ioc h (2*h), residual (C i) q s t ^ 2) ≤ B) :
    ∃ t ∈ Ioc h (2*h), ∃ R ⊆ Q, (1-ρ) * (Q.card:ℝ) ≤ R.card ∧
      ∀ q ∈ R, ∀ i s,
      |observed (C i) q s t - (log (1/t) - (C i).constant)| ≤ δ + 2*h := by
  let f := fun q (j : Fin n × Bool) t => residual (C j.1) q j.2 t ^ 2
  let good := fun q t => ∀ i s,
    |observed (C i) q s t - (log (1/t) - (C i).constant)| ≤ δ + 2*h
  refine (select_many (a := h) (b := 2*h) (δ := δ) (ρ := ρ) (K := 2*n*B)
    Q (fun q t => ∑ j, f q j t) good (by linarith) hd (by linarith)
    (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) ?_ ?_).1
  · intro q hq
    have H := sum_cost (K := B) (a := h) (b := 2*h) (f q) (fun j => bound q hq j.1 j.2)
    simpa [mul_comm] using H
  · intro q _ t ht ht' i s
    have he := (Finset.single_le_sum (f := fun j => f q j t) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ (i,s))).trans ht'
    have hr : |residual (C i) q s t| ≤ δ :=
      le_of_sq_le_sq (by rw [sq_abs]; exact he) hd.le
    exact (abs_sub_le _ (profile (C i) t) _).trans
      (add_le_add hr ((near_origin _ (hh.trans ht.1) (ht.2.trans hs)).trans ht.2))

private lemma small_exp {v : ℝ} (hv : 0 < v) (hu : v ≤ 1/8) :
    exp v ≤ 1+2*v := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-v)) (exp_pos v).le
  rw [← exp_add, add_neg_cancel, exp_zero] at h
  apply le_of_mul_le_mul_left _ (show 0 < 1-v by linarith)
  nlinarith

/- The ideal step function has precisely one possible increment in the band. -/
private lemma isolate {p M : ℕ} (hM : 2 ≤ M) (hp : p ∈ primes M)
    {v : ℝ} (hv : v ∈ widths M) :
    ⌊exp (log p + v)⌋₊ = p ∧ ⌊exp (log p - v)⌋₊ = p-1 := by
  obtain ⟨pr,ht,hm⟩ := prime_info hp
  obtain ⟨ha,hb,hc⟩ := rad hM
  have pp : 0 < (p:ℝ) := by linarith
  have vp : 0 < v := lt_trans (by linarith) hv.1
  have pv : (p:ℝ)*v ≤ 1/4 :=
    (mul_le_mul hm hv.2 vp.le (Nat.cast_nonneg _)).trans hc.le
  have he := small_exp vp (hv.2.trans hb)
  rw [Nat.floor_eq_iff (exp_pos _).le, Nat.floor_eq_iff (exp_pos _).le,
    Nat.cast_sub (by linarith [pr.two_le] : 1 ≤ p), Nat.cast_one,
    sub_eq_add_neg (log p), exp_add, exp_add, exp_log pp]
  exact ⟨⟨by nlinarith [one_le_exp_iff.mpr vp.le], by nlinarith⟩,
    ⟨by nlinarith [add_one_le_exp (-v)],
      by nlinarith [exp_lt_one_iff.mpr (neg_lt_zero.mpr vp)]⟩⟩

/- Bound the smooth difference directly by a ratio, without asymptotic notation. -/
private lemma smooth {p v : ℝ} (hp : 2 ≤ p) (hv : 0 < v) (hu : v ≤ 1/8) :
    0 ≤ log (1-exp (-(log p + v))) - log (1-exp (-(log p - v))) ∧
    p * (log (1-exp (-(log p + v))) - log (1-exp (-(log p - v)))) ≤ 12*v := by
  have pp : 0 < p := by linarith
  have he := small_exp hv hu
  have ha : exp (-(log p + v)) = exp (-v) / p := by
    rw [neg_add, exp_add, exp_neg (log p), exp_log pp, div_eq_mul_inv, mul_comm]
  have hb : exp (-(log p - v)) = exp v / p := by
    rw [neg_sub, exp_sub, exp_log pp]
  rw [ha,hb]
  let A := 1 - exp (-v) / p
  let D := 1 - exp v / p
  have hd : 1/4 ≤ D := by
    have h : exp v / p ≤ 3/4 := (div_le_iff₀ pp).mpr (by linarith)
    unfold D
    linarith
  have dp : 0 < D := by linarith
  have hda : D ≤ A := sub_le_sub_left
    (div_le_div_of_nonneg_right (exp_le_exp.mpr (by linarith)) pp.le) _
  have hlog := log_le_sub_one_of_pos (div_pos (dp.trans_le hda) dp)
  rw [log_div (dp.trans_le hda).ne' dp.ne'] at hlog
  refine ⟨sub_nonneg.mpr (log_le_log dp hda), (mul_le_mul_of_nonneg_left hlog pp.le).trans ?_⟩
  have heq : p * (A/D - 1) = (exp v - exp (-v)) / D := by
    rw [div_sub_one dp.ne', ← mul_div_assoc]
    congr 1
    unfold A D
    field_simp
    ring
  rw [heq, div_le_iff₀ dp]
  nlinarith [add_one_le_exp (-v)]

private lemma ideal_step (E : Data) {p M : ℕ} (hM : 2 ≤ M) (hp : p ∈ primes M)
    {v : ℝ} (hv : v ∈ widths M) :
    |(-(p:ℝ) / log p) * (profile E (log p + v) - profile E (log p - v)) -
      (E.trace p:ℝ)| ≤ 6 / M := by
  obtain ⟨pr,ht,_⟩ := prime_info hp
  have pp : 0 < (p:ℝ) := by linarith
  have lp := log_half ht
  have pl : 0 < log p := by linarith
  obtain ⟨ha,hb,hc⟩ := rad hM
  have vp : 0 < v := lt_trans (by linarith) hv.1
  obtain ⟨h1,h2⟩ := isolate hM hp hv
  let u := log (1-exp (-(log p + v))) - log (1-exp (-(log p - v)))
  obtain ⟨hu,hu'⟩ := smooth ht vp (hv.2.trans hb)
  have eq : profile E (log p + v) - profile E (log p - v) =
      -(E.trace p:ℝ) * log p / p - u := by
    rw [profile,profile,h1,h2,← E.jump p pr]
    unfold u
    ring
  rw [eq, show -(p:ℝ) / log p * (-(E.trace p:ℝ) * log p / p - u) - (E.trace p:ℝ) =
      (p:ℝ)*u / log p by field_simp; ring]
  have uu : 0 ≤ u := hu
  rw [abs_of_nonneg (by positivity)]
  calc
    _ ≤ 24 * v := (div_le_iff₀ pl).mpr (by
      change (p:ℝ)*u ≤ 12*v at hu'
      nlinarith)
    _ ≤ 24 * radius M := by linarith [hv.2]
    _ = 6 / M := by unfold radius; ring

private lemma cancel_center (E : Data) {q p : ℕ} (hq : 0 < q)
    (hp : 0 < (p:ℝ)) (s : Bool) (v : ℝ) :
    reading E q s p v = (-(p:ℝ) / log p) *
      (observed E q s (log p + v) - observed E q s (log p - v)) := by
  have hn := (E.norm_pos q hq).ne'
  have hprod : ∀ t : ℝ, E.product (exp t) ≠ 0 := fun t => (E.positive _ (exp_pos _)).ne'
  have he (a b : ℝ) : log (E.product (exp a) / E.product (exp b)) =
      log (E.product (exp a) / E.normal q) - log (E.product (exp b) / E.normal q) := by
    rw [log_div (hprod _) (hprod _), log_div (hprod _) hn, log_div (hprod _) hn]
    ring
  cases s
  · simp only [reading, observed, orient, Bool.false_eq_true, ite_false]
    have z : exp q * (p:ℝ)⁻¹ = exp (q - log p) := by rw [exp_sub, exp_log hp,div_eq_mul_inv]
    rw [z, ← exp_add, ← exp_add, he,
      show (q:ℝ) - log p + v = q + -(log p - v) by ring,
      show (q:ℝ) - log p + -v = q + -(log p + v) by ring]
    ring
  · simp only [reading, observed, orient, ite_true]
    have z : exp q * (p:ℝ) = exp (q + log p) := by rw [exp_add, exp_log hp]
    rw [z, ← exp_add, ← exp_add, he, add_assoc, add_assoc, ← sub_eq_add_neg (log p)]
    ring

private lemma recover (E : Data) {q p M : ℕ} (hM : 2 ≤ M) (hq : 0 < q)
    (s : Bool) (hp : p ∈ primes M) {δ v : ℝ} (hd : 0 < δ) (hv : v ∈ widths M)
    (h : energy M (residual E q s) v ≤ δ^2) :
    |reading E q s p v - (E.trace p:ℝ)| ≤ 2*δ + 6 / M := by
  let k := -(p:ℝ) / log p
  let r := residual E q s
  let x := log p + v
  let y := log p - v
  have pp : 0 < (p:ℝ) := by linarith [(prime_info hp).2.1]
  have hz : ((p:ℝ) / log p)^2 * (r x ^ 2 + r y ^ 2) ≤ δ^2 := by
    apply le_trans _ h
    exact Finset.single_le_sum (f := fun l : ℕ =>
      ((l:ℝ)/log l)^2 * (r (log l + v)^2 + r (log l - v)^2))
      (fun _ _ => by positivity) hp
  have hx : (k * r x)^2 + (k * r y)^2 ≤ δ^2 := by
    unfold k
    rw [mul_pow,mul_pow,← mul_add,neg_div,neg_sq]
    exact hz
  have left : |k * r x| ≤ δ :=
    le_of_sq_le_sq (by rw [sq_abs]; linarith [sq_nonneg (k*r y)]) hd.le
  have right : |k * r y| ≤ δ :=
    le_of_sq_le_sq (by rw [sq_abs]; linarith [sq_nonneg (k*r x)]) hd.le
  have eq : reading E q s p v - (E.trace p:ℝ) = (k*r x - k*r y) +
      (k * (profile E x - profile E y) - (E.trace p:ℝ)) := by
    rw [cancel_center E hq pp]
    unfold x y k r residual
    ring
  rw [eq,two_mul]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add left right)) (ideal_step E hM hp hv))

-- Target
/-- One width recovers all the traces at many centers. The last bound also
controls the measure of failing widths separately at every original center. -/
theorem common_width {n : ℕ} (C : Fin n → Data) (Q : Finset ℕ) {M : ℕ}
    {B δ ρ : ℝ} (hM : 2 ≤ M) (hq : ∀ q ∈ Q, 0 < q) (hB : 0 ≤ B) (hd : 0 < δ)
    (margin : 2*δ + 6 / M < (1:ℝ)/2)
    (cost : 2 * n * (96 * ((M:ℝ) / log M)^2 * B) ≤ radius M / 2 * ρ * δ^2)
    (bound : ∀ q ∈ Q, ∀ i s, Window M (residual (C i) q s) B) :
    (∃ v ∈ widths M, ∃ R ⊆ Q, (1-ρ) * (Q.card:ℝ) ≤ R.card ∧
      ∀ q ∈ R, Accurate C M q δ v) ∧
    ∀ q ∈ Q, volume {v ∈ widths M | ¬ Accurate C M q δ v} ≤
      ENNReal.ofReal (radius M / 2 * ρ) := by
  let f := fun q (j : Fin n × Bool) => energy M (residual (C j.1) q j.2)
  have ha := (rad hM).1
  have eq : radius M - radius M / 2 = radius M / 2 := by ring
  have hn (q) (v) (j : Fin n × Bool) : 0 ≤ f q j v :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  rw [← eq]
  refine select_many (a := radius M / 2) (b := radius M) (δ := δ) (ρ := ρ)
    (K := 2*n*(96 * ((M:ℝ) / log M)^2 * B)) Q (fun q t => ∑ j, f q j t)
    (fun q v => Accurate C M q δ v) (by linarith) hd (by rw [eq]; exact cost)
    (fun q v => Finset.sum_nonneg (fun j _ => hn q v j)) ?_ ?_
  · intro q h
    have H := sum_cost (a := radius M / 2) (b := radius M)
      (K := 96 * ((M:ℝ) / log M)^2 * B) (f q) fun j =>
        weighted_budget hM hB (bound q h j.1 j.2)
    simpa [mul_comm] using H
  · intro q h v hv hv' i s p hp
    have he := (Finset.single_le_sum (f := fun j => f q j v) (fun j _ => hn q v j)
      (Finset.mem_univ (i,s))).trans hv'
    have hr := recover (C i) hM (hq q h) s hp hd hv he
    refine ⟨hr,round_eq_iff.mpr ?_⟩
    obtain ⟨hl,hu⟩ := abs_lt.mp (hr.trans_lt margin)
    exact ⟨by linarith,by linarith⟩

end PrimeBands
