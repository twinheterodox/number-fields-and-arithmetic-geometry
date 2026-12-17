module

public import MockCoefficients.LimitData
public import MockCoefficients.ResidueForm
public import MockCoefficients.JetChain

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Arithmetic

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open UpperHalfPlane ModularForm CongruenceSubgroup MatrixGroups LaurentSeries
open scoped Classical ModularForm Modular Manifold
open Arcs
variable {N : ℕ} [NeZero N] {k : ℤ} {f g : ℍ → ℂ}

open Jet Coordinates Projection Filter
open scoped Matrix ComplexConjugate Topology
variable {M p r : ℕ} {F G H J : ℂ → ℂ} {a c : ℂ}

theorem level_factor {s : Change} (hs : s ∈ CongruenceSubgroup.Gamma (M*p)) :
    ∃ g ∈ CongruenceSubgroup.Gamma M, Intertwines p 0 s g := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Gamma_mem.mp hs
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₃
  rw [Nat.cast_mul] at hc
  have hd := s.det_coe
  rw [Matrix.det_fin_two,hc] at hd
  let g : Change := ⟨!![s 0 0, (p:ℤ) * s 0 1; (M:ℤ) * c, s 1 1], by
    simp [Matrix.det_fin_two]
    linear_combination hd⟩
  let φ := ZMod.castHom (dvd_mul_right M p) (ZMod M)
  have hg : g ∈ CongruenceSubgroup.Gamma M := by
    rw [Gamma_mem]
    refine ⟨?_,?_,?_,?_⟩
    · change ((s 0 0 : ℤ) : ZMod M) = 1
      simpa using congrArg φ h₁
    · change (((p:ℤ) * s 0 1 : ℤ) : ZMod M) = 0
      have he : ((s 0 1 : ℤ) : ZMod M) = 0 := by simpa using congrArg φ h₂
      rw [Int.cast_mul,he,mul_zero]
    · change (((M:ℤ) * c : ℤ) : ZMod M) = 0
      simp
    · change ((s 1 1 : ℤ) : ZMod M) = 1
      simpa using congrArg φ h₄
  refine ⟨g,hg,?_⟩
  simp [Intertwines,g,hc,mul_comm,mul_assoc]

theorem combine_shadows (h : WithShadow r F G) (j : WithShadow r H J) (c : ℂ) :
    WithShadow r (F + c • H) (G + conj c • J) := by
  refine ⟨fun u hu => (h.smooth _ hu).add (contDiffAt_const.mul (j.smooth _ hu)),
    fun u hu => (h.holo _ hu).add ((differentiableAt_const _).mul (j.holo _ hu)),?_⟩
  intro u hu
  have hf := (h.smooth u hu).differentiableAt (by simp)
  have hj := (j.smooth u hu).differentiableAt (by simp)
  have he : db (F + c • H) u = db F u + c * db H u := by
    exact (diff_add hf ((differentiableAt_const c).mul hj) Complex.I).trans
      (congrArg (db F u + ·) (diff_const_mul hj Complex.I c))
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,← h.shadow u hu,← j.shadow u hu,
    xi_db,he,map_add,map_mul]
  ring

def removeTrace (p : ℕ) (c : ℂ) (F : ℂ → ℂ) :=
  project (1:ℕ) p 0 F + c • dilate (p^2) F

def traceShadow (p r : ℕ) (c : ℂ) (G : ℂ → ℂ) :=
  projectedShadow (1:ℕ) p 0 G + conj c • newShadow (p^2) r G

theorem remove_polar {K : IntermediateField ℚ ℂ} (hp : 0 < p) (hc : c ∈ K)
    (hK : algs ≤ K) (h : Polar K k (restrictH F)) :
    Polar K k (restrictH (removeTrace p c F)) := by
  intro γ
  have he : restrictH (removeTrace p c F) =
      restrictH (project (1:ℕ) p 0 F) + c • restrictH (dilate (p^2) F) := rfl
  rw [he,SlashAction.add_slash,SL_smul_slash,dilate_move (pow_pos hp 2)]
  exact .add (Coordinates.projected h hK 1 p 0 γ) (.smul hc (h.change hK _ _ γ))

theorem remove_maass (h : Maass M r F G) (hp : 0 < p) (c : ℂ) :
    Maass (M*p^2) r (removeTrace p c F) (traceShadow p r c G) := by
  have hs : WithShadow r (removeTrace p c F) (traceShadow p r c G) :=
    combine_shadows (h.toWithShadow.projected (1:ℕ) p 0)
      (dilate_smooth (pow_pos hp 2) h.toWithShadow) c
  have hh := remove_polar hp (c := c) (by trivial) le_top h.growth
  refine ⟨hs,mul_pos h.level (pow_pos hp 2),?_,hh,fun γ => ?_⟩
  · intro γ hγ
    have he : restrictH (removeTrace p c F) =
        restrictH (project (1:ℕ) p 0 F) + c • restrictH (dilate (p^2) F) := rfl
    obtain ⟨g,hg,hi⟩ := level_factor hγ
    rw [he,SlashAction.add_slash,SL_smul_slash,dilate_move (pow_pos hp 2),
      hi.slash,h.invariant g hg]
    exact congrArg (· + _) ((h.projected hp 1 0).invariant γ hγ)
  · rw [← cuspShadow_eq]
    apply (hs.acted γ).decay (K := ⊤)
    rw [acted_eq]
    exact hh γ

end Arithmetic
end MockCoefficients
