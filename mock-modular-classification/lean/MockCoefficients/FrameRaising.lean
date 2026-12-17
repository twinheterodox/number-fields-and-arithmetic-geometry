module

public import MockCoefficients.FrameLayers

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Arcs Jet Wronskian Monodromy UpperHalfPlane CongruenceSubgroup
open scoped Matrix MatrixGroups Modular ModularForm
variable {Γ : Subgroup Change} {w b k l r i : ℕ} {f g : ℂ → ℂ}

def raising (w k r : ℕ) (f : ℂ → ℂ) (z : ℂ) :=
  thetaSquare z * delta w f z - ((k:ℂ)-r) * line w z * f z

theorem layer_delta (h : Scalar Γ l b f) (w i : ℕ) {z : ℂ} (hz : z ∈ upper) :
    delta w (layer w i f) z = delta w f z * line w z ^ i +
      f z * (i * line w z ^ (i-1) * delta w (line w) z) := by
  have hd := ((h.holo z hz).differentiableAt.hasDerivAt.mul
    (((line_growth w).holo z hz).differentiableAt.hasDerivAt.pow i)).deriv
  change deriv (layer w i f) z = deriv f z * line w z ^ i +
    f z * (i * line w z ^ (i-1) * deriv (line w) z) at hd
  rw [delta,hd,delta,delta]
  ring

theorem layer_formula (h : Scalar Γ l b f) (w i r : ℕ) {z : ℂ} (hz : z ∈ upper) :
    raising w (l+3*i) r (layer w i f) z =
      layer w i (covariant w l f) z +
        i * layer w (i-1) (fun t => curvature w t * f t) z +
        ((r:ℂ)-i) * layer w (i+1) f z := by
  rw [raising,layer_delta h w i hz]
  simp only [layer,covariant,curvature]
  change thetaSquare z * _ - _ = (thetaSquare z * delta w f z -
    l * line w z * f z) * line w z ^ i + _ + _
  cases i with
  | zero => simp; ring
  | succ i =>
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
      Nat.cast_succ,pow_succ]
    ring

theorem lower_layer (h : Scalar Γ l b f) (hΓ : Γ ≤ Gamma 4) (w : ℕ) (hi : i ≤ r) :
    Layers Γ w (l+3*i+3) b r (fun z => i * layer w (i-1) (fun t => curvature w t * f t) z) := by
  cases i with
  | zero =>
    simp only [Nat.cast_zero,zero_mul]
    exact (scalar_zero _ _ _).layers _ _
  | succ i =>
    have hh := (scalar_curvature hΓ w).mul h
    rw [zero_add] at hh
    exact (Layers.basis hh (w := w) (r := r) (k := l+3*(i+1)+3) (i := i+1-1) (by omega) (by omega)).scale _

theorem upper_layer (h : Scalar Γ l b f) (w : ℕ) (hi : i ≤ r) :
    Layers Γ w (l+3*i+3) b r (fun z => ((r:ℂ)-i) * layer w (i+1) f z) := by
  rcases hi.eq_or_lt with he | he
  · simp only [he,sub_self,zero_mul]
    exact (scalar_zero _ _ _).layers _ _
  exact (Layers.basis h (w := w) (r := r) (k := l+3*i+3) (i := i+1) he (by omega)).scale _

end FrameSpan
end MockCoefficients
