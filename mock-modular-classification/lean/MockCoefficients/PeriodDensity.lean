module

public import MockCoefficients.SieveRank
public import MockCoefficients.ScaleFrequency

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Eigenforms
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
open Finset Filter UpperHalfPlane
open scoped Classical ComplexConjugate ModularForm Modular
variable {r M N : ℕ}

open Arithmetic Jet Arcs Coordinates
variable [NeZero N] {g : CuspSpace N r}
variable {L : Copy r N → Option (ActiveClass g)}

open Density Filter
open scoped Topology

theorem densityClaims.unscale {d q b : ℕ} {a a' : ℕ → ℂ} (hd : 0 < d)
    (he : ∀ n : ℕ, 0 < n → a' (d*n-1) = a (n-1))
    (h : densityClaims a' (d*q) (d*b)) : densityClaims a q b := by
  have ht (n : ℕ) (hn : 0 < n) : transcends a' (d*n) ↔ transcends a n := by
    rw [Density.transcends,Density.transcends,he n hn]
  obtain ⟨δ,hδ,hp⟩ := h
  refine ⟨δ,?_,?_⟩
  · have hm : Tendsto (fun X : ℕ => d*X) atTop atTop :=
      tendsto_atTop_mono (fun X => Nat.le_mul_of_pos_left X hd) tendsto_id
    exact (hδ.comp hm).congr' (.of_forall fun X => scaled_frequency hd ht X)
  rcases hp with ⟨hz,hz'⟩|⟨hv,hv'⟩
  · left
    refine ⟨hz,fun n hn hr => ?_⟩
    rw [← he n hn]
    exact hz' _ (Nat.mul_pos hd hn) (hr.mul_left' d)
  right
  refine ⟨hv,hv'.undilate hd ?_⟩
  rintro n hn ⟨hr,hs⟩
  obtain ⟨m,rfl⟩ := multiple_in_class hr
  have hm := Nat.pos_of_mul_pos_left hn
  exact ⟨m,hm,rfl,Nat.ModEq.mul_left_cancel' hd.ne' hr,(ht m hm).mp hs⟩

omit [NeZero N] in
theorem original_density {w t e d q : ℕ} {F G : ℂ → ℂ} (hq : 0 < q) (b : ℕ)
    (h : Maass (w*t) r F G) (c : CuspData w d F G)
    (u : CuspData 1 e (dilate (w*t) F) (newShadow (w*t) r G))
    (ha : ∀ q : ℕ, 0 < q → ∀ b, densityClaims
      (Arithmetic.sequence 1 e r (dilate (w*t) F) (newShadow (w*t) r G)) q b) :
    densityClaims (Arithmetic.sequence w d r F G) q b := by
  have ht := Nat.pos_of_mul_pos_left h.level
  refine densityClaims.unscale ht (fun n hn => ?_) (ha _ (mul_pos ht hq) _)
  have hc : CuspData (↑(1:ℕ)) e (dilate (w*t) F) (newShadow (w*t) r G) := by simpa using u
  rw [Arithmetic.sequence,Arithmetic.sequence,Nat.sub_add_cancel (Nat.mul_pos ht hn),
    Nat.sub_add_cancel hn,sparse_coefficient h c hc (Nat.mul_pos ht hn),
    ite_eq_left (dvd_mul_right ..),Nat.mul_div_cancel_left _ ht]

end Eigenforms
end MockCoefficients
