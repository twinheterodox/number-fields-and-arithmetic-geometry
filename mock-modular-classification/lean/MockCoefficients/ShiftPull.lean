module

public import MockCoefficients.PrimitivePlanes
public import MockCoefficients.TranslatedLevel

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Jet
open Complex Projection Filter Function
open scoped ComplexConjugate Topology ContDiff Classical

open UpperHalfPlane hiding I
open Arcs Coordinates Finset
open scoped Modular ModularForm

variable {M r q w d : ℕ} {F G : ℂ → ℂ} {z : ℂ}
open CongruenceSubgroup Polynomial
open scoped Matrix MatrixGroups
variable {L N : ℕ}

theorem shift_lift (hq : 0 < q) (t : ℤ) (hn : L*q^2 ∣ N)
    {s : Change} (hs : s ∈ Gamma1 N) :
    ∃ g ∈ Gamma1 L, Intertwines 1 ((t:ℚ)/q) s g := by
  obtain ⟨h₁,h₄,h₃⟩ := (Gamma1_mem ..).mp (OAI.NumberTheory.Transcendence.MixedTate.Modular.gamma1_le hn hs)
  obtain ⟨a,ha⟩ := write_diagonal h₁
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₃
  obtain ⟨d,hd⟩ := write_diagonal h₄
  push_cast at ha hc hd
  have he := s.det_coe
  rw [Matrix.det_fin_two,ha,hc,hd] at he
  let g : Change := ⟨!![s 0 0 + L*q*t*c, s 0 1 + L*q*t*(d-a) - L*t^2*c;
    s 1 0, s 1 1 - L*q*t*c],by
      simp [Matrix.det_fin_two,ha,hc,hd]
      linear_combination he⟩
  refine ⟨g,?_,?_⟩
  · rw [Gamma1_mem]
    simp [g,ha,hc,hd]
  have hq' : (q:ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  simp [Intertwines,g,ha,hc,hd]
  repeat' apply And.intro
  all_goals first | solve | field_simp | (field_simp; ring)

theorem rational_shift_upper (a : ℚ) (u : ℂ) (hu : u ∈ upper) : u + a ∈ upper := by
  change 0 < (u+(a:ℂ)).im
  simpa using (show 0 < u.im from hu)

def shiftForm (a : ℚ) : Differential →ₗ[ℂ] Differential where
  toFun A x u v := A (x+a) (u+a) v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shift_section (hq : 0 < q) (t : ℤ) (hn : L*q^2 ∣ N) {S : ℂ → ℂ → ℂ}
    (hs : PolynomialSection (Gamma1 L) r S) :
    PolynomialSection (Gamma1 N) r (fun x u => S (x+↑((t:ℚ)/q)) (u+↑((t:ℚ)/q))) := by
  let a : ℚ := (t:ℚ)/q
  constructor
  · intro u hu
    obtain ⟨p,hp,he⟩ := hs.poly _ (rational_shift_upper a u hu)
    refine ⟨p.comp (X+C (a:ℂ)),natDegree_comp_le.trans ?_,fun x => ?_⟩
    · exact (Nat.mul_le_mul hp (natDegree_add_le _ _ |>.trans (by simp))).trans (Nat.mul_one _).le
    · simpa only [eval_comp,eval_add,eval_X,eval_C] using (he (x+(a:ℂ)))
  · intro x
    exact (hs.diff (x+a)).comp (differentiableOn_id.add_const _) (fun u hu => rational_shift_upper a u hu)
  · intro γ hγ z x hx
    obtain ⟨g,hg,he⟩ := shift_lift hq t hn hγ
    have h₁ := congrArg ((↑) : ℚ → ℂ) he.1
    have h₂ := congrArg ((↑) : ℚ → ℂ) he.2.1
    have h₃ := congrArg ((↑) : ℚ → ℂ) he.2.2.1
    have h₄ := congrArg ((↑) : ℚ → ℂ) he.2.2.2
    push_cast at h₁ h₂ h₃ h₄
    have hd : den g (x+a) = den γ x := by
      unfold den lin a
      push_cast
      linear_combination x*h₃ + h₄
    have hm : mob g (x+a) = mob γ x + a := by
      change lin (g 0 0) (g 0 1) (x+a) / den g (x+a) =
        lin (γ 0 0) (γ 0 1) x / den γ x + a
      rw [hd,div_add' _ _ _ hx]
      congr 1
      unfold den lin a
      push_cast
      linear_combination x*h₁ + h₂
    have ht := hs.transform g hg (move one_pos a z) (x+a) (by rwa [hd])
    rw [he.action one_pos,hd,hm] at ht
    simpa only [move,affine,Rat.cast_one,one_mul] using ht

theorem shift_exact (hq : 0 < q) (t : ℤ) (hn : L*q^2 ∣ N) (r : ℕ) :
    exactForms (Gamma1 L) r ≤ (exactForms (Gamma1 N) r).comap (shiftForm ((t:ℚ)/q)) := by
  rintro A ⟨S,hs,he⟩
  let a : ℚ := (t:ℚ)/q
  refine ⟨_,shift_section hq t hn hs,fun x u hu v => ?_⟩
  have ht := (hs.diff (x+a)).differentiableAt (upper_open.mem_nhds (rational_shift_upper a u hu))
  change fderiv ℝ (S (x+a) ∘ (fun z => z+(a:ℂ))) u v = _
  erw [fderiv_comp u ht (differentiableAt_id.add_const _),ContinuousLinearMap.comp_apply,
    he _ _ (rational_shift_upper a u hu)]
  simp [shiftForm,a]

def shiftClass (hq : 0 < q) (t : ℤ) (hn : L*q^2 ∣ N) (r : ℕ) :
    Coh L r →ₗ[ℂ] Coh N r := (exactForms (Gamma1 L) r).mapQ (exactForms (Gamma1 N) r)
      (shiftForm ((t:ℚ)/q)) (shift_exact hq t hn r)
end Jet
end MockCoefficients
