module

public import Translation

@[expose] public section
noncomputable section
namespace PrimeBands
open Real Set MeasureTheory

def Separated (Q : Finset ℕ) (L : ℝ) : Prop :=
  ∀ q ∈ Q, ∀ r ∈ Q, q < r → (q : ℝ) + 2*L ≤ r

private theorem log_band {q p M : ℕ} {s : Bool} {v x : ℝ}
    (hp : p ∈ primes M) (hx : x ∈ primeBand q p s v) :
    log x ∈ Ioc (q + orient s (log p) - v) (q + orient s (log p) + v) := by
  have hp' : (0 : ℝ) < p := by linarith [(prime_info hp).2.1]
  have e : exp q * (if s then (p:ℝ) else (p:ℝ)⁻¹) = exp (q + orient s (log p)) := by
    rw [exp_add]
    cases s <;> simp [orient,exp_neg,exp_log hp']
  dsimp only [primeBand] at hx
  rw [e, ← exp_add, ← exp_add] at hx
  have hx' := (exp_pos _).trans hx.1
  rw [← sub_eq_add_neg] at hx
  exact ⟨(lt_log_iff_exp_lt hx').mpr hx.1, (log_le_iff_le_exp hx').mpr hx.2⟩

private theorem envelope {M p q : ℕ} {v L x : ℝ} {s : Bool}
    (hp : p ∈ primes M) (hv : v ∈ widths M)
    (hwin : log M + radius M ≤ L) (hx : x ∈ primeBand q p s v) :
    (q:ℝ)-L < log x ∧ log x ≤ q+L := by
  obtain ⟨_,hlo,hup⟩ := prime_info hp
  have hl := log_half hlo
  have hu := log_le_log (show (0:ℝ) < p by linarith) hup
  obtain ⟨h1,h2⟩ := log_band hp hx
  have hv' := hv.2
  cases s <;> simp only [orient, Bool.false_eq_true, ↓reduceIte] at h1 h2 <;>
    constructor <;> linarith

private theorem same_center {M q p l : ℕ} {s b : Bool} {v x : ℝ} (hM : 2 ≤ M)
    (hp : p ∈ primes M) (hl : l ∈ primes M) (hv : v ∈ widths M)
    (hx : x ∈ primeBand q p s v) (hy : x ∈ primeBand q l b v) :
    p = l ∧ s = b := by
  obtain ⟨h1,h2⟩ := log_band hp hx
  obtain ⟨g1,g2⟩ := log_band hl hy
  have hv' := hv.2
  have hsmall := (rad hM).2.1
  have a := log_half (prime_info hp).2.1
  have c := log_half (prime_info hl).2.1
  have eq : s = b := by
    cases s <;> cases b <;> first | rfl | (simp [orient] at h1 h2 g1 g2; linarith)
  subst b
  refine ⟨?_,rfl⟩
  rcases lt_trichotomy p l with h|h|h
  · have hs := spacing hp hl h
    cases s <;> simp [orient] at h1 h2 g1 g2 <;> linarith
  · exact h
  · have hs := spacing hl hp h
    cases s <;> simp [orient] at h1 h2 g1 g2 <;> linarith

theorem band_layout {Q : Finset ℕ} {M : ℕ} {v L X : ℝ}
    (hM : 2 ≤ M) (hv : v ∈ widths M) (hwin : log M + radius M ≤ L)
    (hsep : Separated Q L) (hX : 0 < X) (hupper : ∀ q ∈ Q, (q:ℝ)+L < log X) :
    Layout Q M v X := by
  constructor
  · intro q hq p hp s x hx
    have hi := (envelope hp hv hwin hx).2.trans_lt (hupper q hq)
    rcases le_or_gt x 0 with h|h
    · exact h.trans_lt hX
    exact (log_lt_log_iff h hX).mp hi
  intro q hq r hr p hp l hl s b hdiff
  refine disjoint_left.mpr ?_
  intro x hx hy
  have h1 := envelope hp hv hwin hx
  have h2 := envelope hl hv hwin hy
  rcases lt_trichotomy q r with h|h|h
  · linarith [hsep q hq r hr h]
  · subst r
    obtain ⟨rfl,rfl⟩ := same_center hM hp hl hv hx hy
    exact hdiff rfl
  · linarith [hsep r hr q hq h]

/-- Data relative to the predictor C times the r-th power of the logarithm. -/
structure Curve extends Data where
  C : ℝ
  rank : ℕ
  C_pos : 0 < C
  normal_eq : ∀ q : ℕ, normal q = C * (q:ℝ)^rank
  product_meas : Measurable product

/-- Spectral information before translation, separated from the observations. -/
structure Spectrum (E : Curve) where
  U : ℝ → ℝ
  measurable : Measurable U
  profile_eq : SignedProfile E.toData U E.rank
  A : ℝ
  K : ℝ
  K_nonneg : 0 ≤ K
  bound : UnitBound U A
  shape : Sharp E.product U E.C E.rank K

theorem reading_window {E : Curve} (Z : Spectrum E) {q : ℕ} {D T B : ℝ}
    (hrec : UnitBound (fun t => Z.U (q+t) - Z.U t) (D * eps T ^ 2))
    (ht : 0 < T) (hL : 1 ≤ log T) (hq : 2*T ≤ q)
    (hB : transferConstant Z.A D Z.K E.rank * eps T ^ 2 ≤ B) (hB' : 0 ≤ B)
    (s : Bool) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ log T) (hab : b-a ≤ 1) :
    SqBound (residual E.toData q s) a b B := by
  rcases le_or_gt a b with h|h
  · have htr := proposition_seven E.product_meas Z.measurable E.positive E.C_pos Z.K_nonneg
      Z.shape Z.bound hrec ht hL hq
    obtain ⟨hi,hi'⟩ := signed_residual_bound (E.normal_eq q) Z.profile_eq htr s ha h hb hab
    exact ⟨hi,hi'.trans hB⟩
  · simp [SqBound,Ioc_eq_empty_of_le h.le,hB']

def Peak {n : ℕ} (E : Fin n → Curve) (q : ℕ) (t h δ : ℝ) : Prop :=
  ∀ i s, |observed (E i).toData q s t - (log (1/t) - (E i).constant)| ≤ δ + 2*h

/-- Use the same center set for the peak and both readings. Separation
is inherited from the grid. The proportion of exceptional widths is also
controlled at each individual center. -/
theorem joint_readings {n : ℕ} (E : Fin n → Curve) (Z : ∀ i, Spectrum (E i))
    (Q : Finset ℕ) {M : ℕ} {D T B h δ σ ρ X : ℝ}
    (ht : 0 < T) (hL : 1 ≤ log T) (hX : 0 < X)
    (hq : ∀ q ∈ Q, 2*T ≤ q ∧ (q:ℝ)+log T < log X)
    (hsep : Separated Q (log T))
    (hrec : ∀ q ∈ Q, ∀ i, UnitBound (fun t => (Z i).U (q+t) - (Z i).U t) (D * eps T ^ 2))
    (hB : ∀ i, transferConstant (Z i).A D (Z i).K (E i).rank * eps T ^ 2 ≤ B)
    (hB' : 0 ≤ B) (hM : 2 ≤ M) (hwin : log M + radius M ≤ log T)
    (hh : 0 < h) (hs : 2*h ≤ 1/4) (hd : 0 < δ) (hw : 0 < σ) (hr : ρ ≤ 1)
    (cost₁ : 2 * n * B ≤ h * ρ * δ^2)
    (cost₂ : 2 * n * (96 * ((M:ℝ) / log M)^2 * B) ≤ radius M / 2 * ρ * σ^2)
    (margin : 2*σ + 6 / M < (1:ℝ)/2) :
    ∃ t ∈ Ioc h (2*h), ∃ v ∈ widths M, ∃ R ⊆ Q,
      (1-ρ)^2 * (Q.card:ℝ) ≤ R.card ∧ Layout R M v X ∧
      ∀ q ∈ R, Peak E q t h δ ∧ Accurate (fun i => (E i).toData) M q σ v ∧
        volume {w ∈ widths M | ¬ Accurate (fun i => (E i).toData) M q σ w} ≤
          ENNReal.ofReal (radius M / 2 * ρ) := by
  let F := fun i => (E i).toData
  have local_bound (q) (hq' : q ∈ Q) (i) (s) :=
    @reading_window _ (Z i) q D T B (hrec q hq' i) ht hL (hq q hq').1 (hB i) hB' s
  obtain ⟨t, ht', S, hS, hc, hpeak⟩ := common_offsets F Q hh hs hd cost₁
    (fun q h i s => local_bound q h i s hh.le (by linarith) (by linarith))
  have pos (q) (hq' : q ∈ S) : 0 < q := by
    have hu : (0:ℝ) < q := by linarith [(hq q (hS hq')).1]
    exact_mod_cast hu
  have bound (q) (hq' : q ∈ S) (i) (s) : Window M (residual (F i) q s) B :=
    fun a b ha hb hab => local_bound q (hS hq') i s ha (hb.trans hwin) hab
  obtain ⟨⟨v,hv,R,hR,hrc,ha⟩,he⟩ := common_width F S hM pos hB' hw margin cost₂ bound
  have sub := hR.trans hS
  refine ⟨t,ht',v,hv,R,sub,?_,?_,fun q u => ⟨hpeak q (hR u),ha q u,he q (hR u)⟩⟩
  · rw [sq,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hr)).trans hrc
  · exact band_layout hM hv hwin
      (fun q u r w => hsep q (sub u) r (sub w)) hX (fun q u => (hq q (sub u)).2)

end PrimeBands
