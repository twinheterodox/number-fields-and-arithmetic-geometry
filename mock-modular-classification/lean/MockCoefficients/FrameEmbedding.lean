module

public import MockCoefficients.FrameRecursion
public import MockCoefficients.TaylorScale

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Minors Monodromy PowerSeries
variable {R K : Type} [CommRing R] [Field K] {Y : ℕ}

def send (ρ : R →+* ℂ) := Units.map (PowerSeries.map ρ).toMonoidHom

theorem send_val (ρ : R →+* ℂ) (v : (PowerSeries R)ˣ) :
    (send ρ v).val = PowerSeries.map ρ v.val := rfl

theorem send_term (ρ : R →+* ℂ) (v : (PowerSeries R)ˣ) (h m : ℕ) (c : R) :
    PowerSeries.map ρ (localTerm v h m c) = localTerm (send ρ v) h m (ρ c) := by
  have he (j : ℤ) : PowerSeries.map ρ (v^j).val = ((send ρ v)^j).val :=
    congrArg Units.val (map_zpow (send ρ) v j)
  rw [localTerm,localTerm,map_mul,map_mul,map_C,map_pow,map_X,he]

theorem send_part (ρ : R →+* ℂ) (v : (PowerSeries R)ˣ) (h M n : ℕ) (c : ℕ → R) :
    PowerSeries.map ρ (sample (range M) (fun i => localTerm v h i (c i))
      (fun i => (i:ℤ)-h) n) = part (send ρ v) h M (ρ ∘ c) n := by
  simp only [part,sample,map_sum,map_mul,map_intCast,send_term,Function.comp_apply]

theorem send_reexpand (ρ : R →+* ℂ) (v : (PowerSeries R)ˣ) (h M : ℕ) (c : ℕ → R) :
    PowerSeries.map ρ (reexpand v h M c) = reexpand (send ρ v) h M (ρ ∘ c) := by
  simp only [reexpand,map_sum,send_term,Function.comp_apply]

theorem send_total (ρ : R →+* ℂ) (g : ℕ → PowerSeries R) (j N : ℕ) :
    PowerSeries.map ρ (totalCut g j N) =
      totalCut (fun i => PowerSeries.map ρ (g i)) j N := by
  simp only [totalCut,map_sum,map_prod]

theorem agree_total {a b : ℕ → PowerSeries ℂ} (ha : ∀ i, Agree Y (a i) (b i)) (j N : ℕ) :
    Agree Y (totalCut a j N) (totalCut b j N) := by
  unfold totalCut
  apply agree_sum
  intro v
  apply agree_prod
  exact fun i => ha _

end FrameSpan
end MockCoefficients
