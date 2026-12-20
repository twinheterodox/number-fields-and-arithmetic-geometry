module

public import OnoSums.Move

@[expose] public section
noncomputable section
namespace OnoSums

/-- The two Betti coordinates are eigenvectors of the linear conjugation.
The holomorphic vector has nonzero projections on both eigenspaces. -/
structure Frame where
  p : ℂ
  q : ℂ
  hp : p ≠ 0
  hq : q ≠ 0
  t : ℂ
  ht : t ≠ 0
  b : ℂ

namespace Frame
variable (F : Frame)

def period : Mat 2 := !![F.p, F.p * (F.t - F.b); F.q, F.q * (-F.t - F.b)]

/-- Write an acting matrix in the basis w,Cw and return to the algebraic
Betti basis before testing polynomial relations. -/
def acted (g : Mat 2) : Mat 2 :=
  !![F.p, F.p; F.q, -F.q] * g * !![1, -F.b; 0, F.t]

def upper (t b : ℂ) : Mat 2 :=
  !![1, (F.b - b) / F.t; 0, t / F.t]

theorem det_upper {t : ℂ} (ht : t ≠ 0) (b : ℂ) : (F.upper t b).det ≠ 0 := by
  simp [upper,Matrix.det_fin_two,ht,F.ht]

theorem act_upper (s t b : ℂ) :
    F.acted (s • F.upper t b) =
      !![s*F.p, s*F.p*(t-b); s*F.q, s*F.q*(-t-b)] := by
  have ht := F.ht
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [acted,upper,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp <;> ring

theorem parameters_move {R : Paired} {s t b : ℂ} (hs : s ≠ 0)
    (ha : paired R F.period (F.acted (s • F.upper t b))) :
    rationalPair R F.t t ∧ rationalPair R F.b b := by
  rw [act_upper] at ha
  have h₁ : rationalPair R (F.t - F.b) (t-b) := by
    have hh := rationalPair.ratio (ha 0 1) (ha 0 0) F.hp (mul_ne_zero hs F.hp)
    simpa [period,mul_div_cancel_left₀ _ F.hp,mul_div_cancel_left₀ _ (mul_ne_zero hs F.hp)] using hh
  have h₂ : rationalPair R (-F.t - F.b) (-t-b) := by
    have hh := rationalPair.ratio (ha 1 1) (ha 1 0) F.hq (mul_ne_zero hs F.hq)
    simpa [period,mul_div_cancel_left₀ _ F.hq,mul_div_cancel_left₀ _ (mul_ne_zero hs F.hq)] using hh
  have hc : rationalPair R (1/2) (1/2) := by
    have hh : rationalPair R (algebraMap A ℂ (1/2 : A)) (algebraMap A ℂ (1/2 : A)) :=
      rationalPair.direct (R.algebraMap_mem (1/2 : A))
    rw [map_div₀,map_one,map_ofNat] at hh
    exact hh
  have hn : rationalPair R (-1) (-1) := rationalPair.direct (R.neg_mem R.one_mem)
  constructor
  · convert hc.mul (h₁.sub h₂) using 1 <;> ring
  · convert (hn.mul hc).mul (h₁.add h₂) using 1 <;> ring

end Frame
end OnoSums
