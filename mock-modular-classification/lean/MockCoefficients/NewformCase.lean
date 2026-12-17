module

public import MockCoefficients.OneRatio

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
variable {w d e m : ℕ} {F G : ℂ → ℂ} {K : IntermediateField ℚ ℂ}
variable [NeZero N] {g : CuspSpace N r} {i : Copy r N}

variable {s : Weight.Newform r} {z : ℂ}

def nativeCopy (hd : s.level ∣ m) : Copy r (m^2) :=
  ⟨s,m,by rw [sq]; exact Nat.mul_dvd_mul hd (dvd_refl m)⟩

omit [NeZero N] in
theorem native_active [NeZero (m^2)] (hd : s.level ∣ m) (hz : z ≠ 0)
    (hs : restrictH G = z • (s : ℍ → ℂ))
    {g : CuspSpace (m^2) r} (hg : restrictH (newShadow m r G) = (g : ℍ → ℂ)) :
    oneActive g (nativeCopy hd) := by
  have hm : 0 < m := (nativeCopy hd).pos
  have he : g = ((m:ℂ)^(r+1) * z) • eigenBasis (m^2) r (nativeCopy hd) := by
    apply DFunLike.coe_injective
    change (g : ℍ → ℂ) = ((m:ℂ)^(r+1) * z) • (eigenBasis (m^2) r (nativeCopy hd) : ℍ → ℂ)
    rw [← hg,eigenBasis_apply]
    funext x
    rw [Pi.smul_apply,smul_eq_mul,(nativeCopy hd).eval]
    have hx := congrFun hs (toReal (Vmat m) • x)
    rw [restrictH,smul_V hm,Pi.smul_apply,smul_eq_mul] at hx
    change (m:ℂ)^(r+1) * G (m*(x:ℂ)) = _ * s (toReal (Vmat m) • x)
    rw [hx,mul_assoc]
  rw [he]
  exact oneActive.of_smul (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hm.ne')) hz) _

omit [NeZero N] in
theorem native_row (h : Maass m r F G) (c : CuspData 1 d F G)
    (b : CuspData 1 e (dilate m F) (newShadow m r G)) (n : ℕ) :
    sequence 1 e r (dilate m F) (newShadow m r G) (m*(n+1)-1) =
      sequence 1 d r F G n := by
  have hx := sparse_coefficient (w := 1) (t := m) (d := d) (e := e) (r := r) (F := F) (G := G)
    (by simpa using h) (by simpa using c) (by simpa using b) (mul_pos h.level (Nat.succ_pos n))
  rw [one_mul,ite_eq_left (dvd_mul_right ..),Nat.mul_div_cancel_left _ h.level] at hx
  rw [Arithmetic.sequence,Nat.sub_add_cancel (mul_pos h.level (Nat.succ_pos n))]
  exact hx

theorem oneActive.conclusion {a a' : ℕ → ℂ} {y : ActiveClass g → ℂ}
    (hk : algs ≤ K) (ha : oneActive g i) (hr : rankClaims K algs a a' g y)
    (hc : onlyCM g → ∀ n, a n ∈ algs)
    (he : ∀ n, a' (i.d*(n+1)-1) = a n) :
    (CM i.f → ∀ n, a n ∈ algs) ∧ (¬ CM i.f → firstRatio K a i.f) := by
  exact ⟨fun ht => hc (ha.only.mpr ht),fun hn => hr.single hk ha hn he⟩

omit [NeZero N] in
theorem newform_case [NeZero (m^2)] (P : ∀ s : Weight.Newform r, PrimitivePlane s)
    (hself : ∀ s : Weight.Newform r, SelfCM s → CM s)
    (hk : algs ≤ K) (hind : AlgebraicIndependent K (ratio P (N := m^2)))
    (h : Maass m r F G) (c : CuspData 1 d F G)
    (hp : Polar algs (-(r:ℤ)) (restrictH F)) (hd : s.level ∣ m) (hz : z ≠ 0)
    (hs : restrictH G = z • (s : ℍ → ℂ)) :
    (CM s → ∀ n, sequence 1 d r F G n ∈ algs) ∧
    (¬ CM s → firstRatio K (sequence 1 d r F G) s) := by
  obtain ⟨e,g,hb,hg,hr,hc,_⟩ := period_rank P hself hk hind h
    (w := 1) (d := d) (by simpa using c) (one_dvd _)
  have ha := native_active hd hz hs hg
  have hx : ∀ n, Arithmetic.sequence 1 e r (dilate m F) (newShadow m r G)
      ((nativeCopy hd).d*(n+1)-1) = Arithmetic.sequence 1 d r F G n := native_row h c hb
  have he := (polar_eq_algs h).mpr hp
  rw [he] at hr
  have hy := ha.conclusion hk hr (fun ht => hc.mpr ⟨hp,ht⟩) hx
  exact hy

end Eigenforms
end MockCoefficients
