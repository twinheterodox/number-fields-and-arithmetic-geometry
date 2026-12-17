module

public import MockCoefficients.FrameEmbedding

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Minors Monodromy PowerSeries
variable {R K : Type} [CommRing R] [Field K] {Y h M : ℕ}

def corrected (ρ : R →+* ℂ) (v : (PowerSeries R)ˣ) (h q : ℕ)
    (f : PowerSeries ℂ) (i : ℕ) :=
  -(exactPart (send ρ v) h f (i+1) *
    PowerSeries.map ρ (moment (project q) (displacement q v) (i+1)))

theorem map_correction {ρ : R →+* ℂ} {v : (PowerSeries R)ˣ}
    {c : ℕ → R} {f : PowerSeries ℂ}
    (he : Agree Y (PowerSeries.map ρ (reexpand v h M c)) f) (q i : ℕ) :
    Agree Y (PowerSeries.map ρ (localCorrection v h M q c i)) (corrected ρ v h q f i) := by
  rw [send_reexpand] at he
  rw [localCorrection,correction,map_neg,map_mul,send_part,corrected]
  exact ((agree_exact he _).mul (agree_self _)).neg

def embed (σ : K →+* ℂ) := σ.comp (forgetIntegral K)

def scaled (σ : K →+* ℂ) (D : ℕ) (f : PowerSeries K) :=
  (D:ℂ) • PowerSeries.map σ (PowerSeries.expand 2 (NeZero.ne 2) f)

variable {v : (PowerSeries (IntegralPart K))ˣ} {f : PowerSeries K}
variable {D : ℕ} {c : ℕ → IntegralPart K}

theorem agree_scaled (σ : K →+* ℂ)
    (hc : ∀ n ≤ Y, forgetIntegral K (coeff n (reexpand v h (Y+1) c)) =
      (D:K) * coeff n (PowerSeries.expand 2 (NeZero.ne 2) f)) :
    Agree Y (PowerSeries.map (embed σ) (reexpand v h (Y+1) c)) (scaled σ D f) := by
  intro n hn
  rw [coeff_map,embed,RingHom.comp_apply,hc n hn,map_mul,map_natCast,scaled,map_smul,
    smul_eq_mul,coeff_map]

theorem agree_approximant (σ : K →+* ℂ)
    (hc : ∀ n ≤ Y, forgetIntegral K (coeff n (reexpand v h (Y+1) c)) =
      (D:K) * coeff n (PowerSeries.expand 2 (NeZero.ne 2) f)) (q j N : ℕ) :
    Agree Y (PowerSeries.map σ (approximant v h Y q c j N))
      (totalCut (corrected (embed σ) v h q (scaled σ D f)) j N) := by
  rw [approximant,← RingHom.comp_apply,← PowerSeries.map_comp,send_total]
  exact agree_total (map_correction (agree_scaled σ hc) q) _ _

end FrameSpan
end MockCoefficients
