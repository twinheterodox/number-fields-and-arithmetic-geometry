module

public import OnoSums.Dominance
public import OnoSums.Separation

@[expose] public section
noncomputable section
namespace OnoSums

open Real

variable {N m n : ℕ}

theorem halfArg_scale (a b : ℕ) (hN : 0 < N) (j : ℕ) :
    halfArg (N*a) (N*b) / ((N*j:ℕ):ℝ) = halfArg a b / (j:ℝ) := by
  unfold halfArg
  push_cast
  rw [show (N:ℝ)*a*(N*b) = (N:ℝ)^2*(a*b) by ring,
    sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)]
  rw [mul_left_comm, mul_div_mul_left _ _ (by positivity)]

theorem scale_term (p : WeightLevel) (a b j : ℕ) :
    summand .modified p (p.N*a) (p.N*b) j =
      ((p.N.totient:ℝ) / p.N) * (unitWeight p.N a b j *
        bessel .modified (p.k-1) (halfArg a b / (j:ℝ))) := by
  have hN := p.positive
  have hp := Nat.totient_pos.mpr hN
  unfold summand
  dsimp only
  rw [halfArg_scale a b hN j,Nat.cast_mul,unitWeight,← mul_assoc]
  congr 1
  by_cases hj : j = 0
  · simp [hj]
  field_simp

theorem normal_series (p : WeightLevel) (a b : ℕ)
    (ht : Summable (tail p.N a b (p.k-1) (halfArg a b))) :
    series .modified p (p.N*a) (p.N*b) =
    ((p.N.totient:ℝ)/p.N) * (bessel .modified (p.k-1) (halfArg a b) +
      ∑' i, tail p.N a b (p.k-1) (halfArg a b) i) := by
  let v := fun i : ℕ => unitWeight p.N a b (i+1) *
    bessel .modified (p.k-1) (halfArg a b / ((i+1:ℕ):ℝ))
  have hv (i : ℕ) : v (i+1) = tail p.N a b (p.k-1) (halfArg a b) i := by
    simp only [v,tail,Nat.add_assoc,Nat.cast_add,Nat.cast_one]
    ring_nf
  have hs : Summable v := (summable_nat_add_iff 1).mp (by simp_rw [hv]; exact ht)
  have hz : v 0 = bessel .modified (p.k-1) (halfArg a b) := by
    have hN := p.positive
    let : NeZero p.N := ⟨hN.ne'⟩
    have hφ := Nat.totient_pos.mpr hN
    simp [v,unitWeight,first_char,ne_of_gt hφ]
  unfold series
  simp_rw [scale_term]
  rw [tsum_mul_left]
  change _ * (∑' i, v i) = _
  rw [hs.tsum_eq_zero_add,hz]
  simp_rw [hv]

/-- The Weil input is used only in weight two. -/
theorem positive (p : WeightLevel) (hw : p.k = 2 → Weil)
    (hm : 0 < m) (hn : 0 < n) (hd : p.N ∣ m) (he : p.N ∣ n) :
    0 < series .modified p m n := by
  obtain ⟨a,rfl⟩ := hd
  obtain ⟨b,rfl⟩ := he
  have ha : 0 < a := Nat.pos_of_mul_pos_left hm
  have hb : 0 < b := Nat.pos_of_mul_pos_left hn
  have hk := p.weight
  obtain ⟨t,ht⟩ := p.parity
  have hν : p.k-1 = 1 ∨ 3 ≤ p.k-1 := by omega
  obtain ⟨hg,hxg⟩ := argument_bound ha hb
  have hx : 0 < halfArg a b := by unfold halfArg; positivity
  have hu := tail_bound_actual hx p.positive ha hb hν (fun h => hw (by omega))
  obtain ⟨hs,hs'⟩ := budget_bound hx _ hg hxg (p.k-1)
  have habs := Summable.of_nonneg_of_le (fun i => abs_nonneg _) hu hs
  rw [normal_series p a b habs.of_abs]
  have hN := p.positive
  have hp := Nat.totient_pos.mpr hN
  apply mul_pos (by positivity)
  have he := (habs.tsum_le_tsum hu hs).trans_lt hs'
  simp_rw [← Real.norm_eq_abs] at habs he
  have ht' := (norm_tsum_le_tsum_norm habs).trans_lt he
  rw [Real.norm_eq_abs] at ht'
  linarith [neg_le_abs (∑' i, tail p.N a b (p.k-1) (halfArg a b) i)]

theorem ono (a : Fourier) (B : Systems WeightLevel) (hr : realization a B)
    (ho : orbit B) (hf : expansion a) (p : WeightLevel)
    (hm : 0 < m) (hn : 0 < n) (hs : series .modified p m n ≠ 0) :
    Transcendental ℚ (series .modified p m n : ℂ) :=
  fun h => nonzero_sums a B hr ho hf .modified p hm hn hs (IsAlgebraic.tower_top (joint a) h)

theorem level_one (a : Fourier) (B : Systems WeightLevel) (hr : realization a B)
    (ho : orbit B) (hf : expansion a) (p : WeightLevel) (hw : p.k = 2 → Weil)
    (hl : p.N = 1) (hm : 0 < m) (hn : 0 < n) :
    Transcendental ℚ (series .modified p m n : ℂ) :=
  ono a B hr ho hf p hm hn
    (positive p hw hm hn (hl ▸ one_dvd _) (hl ▸ one_dvd _)).ne'

end OnoSums
