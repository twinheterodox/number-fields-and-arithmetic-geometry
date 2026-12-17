module

public import MockCoefficients.FrameCrop

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Arcs Jet Wronskian Monodromy UpperHalfPlane CongruenceSubgroup
open scoped Matrix MatrixGroups Modular ModularForm
variable {N b k K : ℕ} {f : ℂ → ℂ} {a : ℕ → ℂ}

def length (N K b : ℕ) :=
  let t := (Gamma N).index
  2*N*(b+1+t*(K+2*t+12*(b+1))+1)

theorem length_large (hN : 0 < N) (hk : k ≤ K) (b : ℕ) :
    let t := capacity (Gamma N) 0 0
    (t:ℝ) * (k+2*(t:ℝ)) + 1 ≤
      12 * ((((length N K b:ℝ)-pole N b)/(2*N)) - (t:ℝ) * ((b:ℝ)+1)) := by
  intro t
  have ht : t = (Gamma N).index := by simp [t,capacity,Slots]
  let x := (Gamma N).index
  rw [ht,length,pole]
  push_cast
  rw [← mul_sub,mul_div_cancel_left₀ _ (by positivity : (2:ℝ)*N ≠ 0)]
  have hk' : (k:ℝ) ≤ K := by exact_mod_cast hk
  have hh := mul_le_mul_of_nonneg_left hk' (show 0 ≤ (x:ℝ) by positivity)
  change (x:ℝ)*(k+2*(x:ℝ))+1 ≤
    12*((b+1+x*((K:ℝ)+2*x+12*(b+1))+1-(b+1))-(x:ℝ)*((b:ℝ)+1))
  linarith [show (0:ℝ) ≤ (x:ℝ)*K by positivity, sq_nonneg (x:ℝ),
    show (0:ℝ) ≤ (x:ℝ)*((b:ℝ)+1) by positivity]

theorem scalar_zero_of_series (hN : 0 < N) (hk : k ≤ K) (h : Scalar (Gamma N) k b f)
    (hs : ∀ z : ℍ, HasSum (fun n => a n * commonParam N z ^ n)
      (commonParam N z ^ pole N b * f z)) (hz : ∀ n < length N K b, a n = 0) :
    restrictH f = 0 := by
  have : NeZero N := ⟨hN.ne'⟩
  have hp : Profile (Gamma N) k 0 0 0 (fun _ => 0) (restrictH f) := by
    intro z
    refine ⟨_,(unit_weight 0 (fun _ => 0)).scale (f z),fun p h' => ?_⟩
    rw [h.invariant _ h',mul_one]
    rfl
  have hg (p : Change) :
      OnStrips (-((b:ℝ)+1)) (restrictH f ∣[(k:ℤ)] p) := by
    have hh : OnStrips 0 (fun z => actionFactor p k z) := by
      have he : OnStrips 0 (fun _ => (1:ℂ)) :=
        fun _ => ⟨1,0,fun _ _ _ => by simp [rate]⟩
      apply he.dom
      intro u hu
      rw [actionFactor,norm_inv,norm_pow,norm_one]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (lower_den p u hu))
    have ht := (h.bound p (b+1) (by linarith)).mul hh
    rw [add_zero] at ht
    rw [funext (moved_weight p k (restrictH f))]
    exact ht
  exact profile_bound hp ⟨f,h.holo,rfl⟩ (by positivity) hg
    (strip_cancel (vanishing_bound hz hs)) (length_large hN hk b)

end FrameSpan
end MockCoefficients
