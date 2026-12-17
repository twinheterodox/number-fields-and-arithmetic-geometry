module

public import MockCoefficients.WeakBridge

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

variable {m l : ℕ}

def extend (f : ℍ → ℂ) := f ∘ ofComplex

theorem restrict_extend (f : ℍ → ℂ) : restrictH (extend f) = f := by
  funext z
  exact comp_ofComplex f z

theorem Essential.family {v : Fin m → ℍ → ℂ} (hv : ∀ i, Essential N l (v i)) :
    ∃ V : Family (Fin m) (Gamma1 N) l, (∀ i, restrictH (V.F i) = v i) ∧
      ∀ g, V.width g = (N : ℝ) := by
  obtain ⟨d,hd⟩ := common_crop (fun i => (hv i).one)
  choose D hD using fun g : Change =>
    common_crop (fun i => ((hv i).weak.slash g⁻¹).expands)
  let V : Family (Fin m) (Gamma1 N) l := {
    F := fun i => extend (v i)
    inv := by
      intro i
      unfold Invariant
      rw [restrict_extend]
      exact (hv i).fixed
    cont := by
      intro i
      rw [restrict_extend]
      exact (hv i).weak.holo.continuous
    d := d
    atInf := by
      intro i
      rw [restrict_extend]
      simpa using from_crop (period_of_gamma1 (hv i).fixed) (hv i).weak.holo (hd i)
    width := fun _ => N
    pos := fun _ => level_pos N
    depth := D
    atAll := by
      intro g i
      rw [atCusp,restrict_extend]
      have hs := (hv i).weak.slash g⁻¹
      exact from_crop hs.period hs.holo (hD g i) }
  exact ⟨V,fun i => restrict_extend _,fun _ => rfl⟩

structure Model (N l m : ℕ) (f : ℍ → ℂ) where
  V : Family (Fin m) (Gamma1 N) l
  c : Fin m → ℂ
  eq : restrictH (V.total c) = f
  width : ∀ g, V.width g = (N:ℝ)
  independent : LinearIndependent ℂ (fun i => restrictH (V.F i))
  local_alg : V.over algs
  local_zero : ∀ g i, V.localRow g (V.depth g) i = 0
  positive : ∀ n i, V.positive n i ∈ algs
  constant : ∀ i, laurent (V.F i) V.d 0 = 0

theorem Essential.model (hf : Essential N l f) : ∃ m, Nonempty (Model N l m f) := by
  obtain ⟨m,v,c,hv,hi,ha,he⟩ := hf.algebraic_family
  obtain ⟨V,hV,hw⟩ := Essential.family (l := l) hv
  have local_eq (g : Change) (i : Fin m) (n : ℕ) :
      V.localRow g n i = rows N (v i ∣[(l:ℤ)] g⁻¹) ((n:ℤ)-V.depth g) := by
    have hs := V.atAll g i
    rw [hw] at hs
    rw [Family.localRow,hw,entry_rows hs,atCusp,hV]
  have pos_eq (i : Fin m) (n : ℕ) :
      laurent (V.F i) V.d n = rows 1 (v i) n := by
    change entry 1 V.d (restrictH (V.F i)) (n+V.d) = _
    rw [entry_one (V.atInf i),hV]
  refine ⟨m,⟨⟨V,c,?_,hw,?_,?_,?_,?_,?_⟩⟩⟩
  · rw [V.restrict_total]
    simp only [hV]
    exact he
  · simp only [hV]
    exact hi
  · intro g n i
    rw [local_eq]
    exact ha i _ _
  · intro g i
    rw [local_eq,sub_self,(hv i).constant]
  · intro n i
    rw [Family.positive,pos_eq,(hv i).one_row]
    simpa only [SlashAction.slash_one] using ha i 1 (N*((n+1:ℕ):ℤ))
  · intro i
    rw [pos_eq,Nat.cast_zero,(hv i).one_zero]

end Arithmetic
end MockCoefficients
