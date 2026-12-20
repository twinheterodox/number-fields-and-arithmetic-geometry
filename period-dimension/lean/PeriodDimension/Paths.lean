module

public import PeriodDimension.Gap

@[expose] public section
noncomputable section
namespace PeriodDimension
variable {m p r : ℕ}

def drops (n : ℕ) (a : Square p) : Prop :=
  ∀ i j : Fin p, j.val < i.val+n → a i j = 0

theorem drops.mul {a b : Square p} {u v : ℕ} (ha : drops u a) (hb : drops v b) :
    drops (u+v) (a*b) := by
  intro i j hj
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k.val < i.val + u
  · rw [ha i k hk,zero_mul]
  · rw [hb k j (by omega),mul_zero]

theorem drops.comm {a b : Square p} {u v : ℕ} (ha : drops u a) (hb : drops v b) :
    drops (u+v) (bracket a b) := by
  intro i j h
  rw [bracket,Matrix.sub_apply, ha.mul hb i j h, hb.mul ha i j (by omega),sub_zero]

theorem drops.scale {a : Square p} {u : ℕ} (ha : drops u a) (c : ℂ) :
    drops u (c • a) := by
  intro i j h
  rw [Matrix.smul_apply, ha i j h,smul_zero]

theorem drops.zero {a : Square p} (ha : drops p a) : a = 0 := by
  ext i j
  exact ha i j (by omega)

namespace Tangent
variable {T : Tangent m p r}

def pathFlag (T : Tangent m p r) : Prop :=
  ∀ a c z, (a,0,c,z) ∈ T.lie → drops 1 c

def lifts (T : Tangent m p r) (n : ℕ) (a : Square 2) : Prop :=
  ∃ c, (a,0,c,0) ∈ T.lie ∧ drops n c

theorem lifts.reverse {n : ℕ} (h : T.lifts n E) (hF : T.projects F) (hp : T.pathFlag) :
    T.lifts 1 F := by
  obtain ⟨c,hc,_⟩ := h
  obtain ⟨v,w,z,hf⟩ := hF
  have hs := T.lie.smul_mem (-2 : ℂ)⁻¹ (T.comm hf (T.comm hf hc))
  simp only [Prod.smul_mk,bracket_zero,smul_zero,double_F,show E 0 1 = 1 from rfl,mul_one,
    inv_smul_smul₀ (show (-2 : ℂ) ≠ 0 by norm_num)] at hs
  exact ⟨_,hs,hp _ _ _ hs⟩

theorem deeper {n : ℕ} (he : T.lifts n E) (hf : T.lifts 1 F) :
    T.lifts (n+1) E := by
  obtain ⟨c,hc,hd⟩ := he
  obtain ⟨x,hx,hy⟩ := hf
  have hs := T.lie.smul_mem (-2 : ℂ)⁻¹ (T.comm hc (T.comm hc hx))
  simp only [Prod.smul_mk,bracket_zero,smul_zero,double_E,show F 1 0 = 1 from rfl,mul_one,
    inv_smul_smul₀ (show (-2 : ℂ) ≠ 0 by norm_num)] at hs
  refine ⟨_,hs,?_⟩
  intro i j hij
  exact ((hd.comm (hd.comm hy)).scale (-2 : ℂ)⁻¹) i j (by omega)

theorem kernel {d : ℕ} (he : T.projects E) (hf : T.projects F) (hs : T.separate)
    (hw : T.weightData d) (hp : T.pathFlag) :
    (E,0,0,0) ∈ T.lie ∧ (F,0,0,0) ∈ T.lie := by
  obtain ⟨c,hc⟩ := root_low hw (first_root he hf hs)
  have hl : T.lifts 0 E := ⟨c,hc,fun i j h => hp E c 0 hc i j (by omega)⟩
  have hl' := hl.reverse hf hp
  have hall (n : ℕ) : T.lifts n E := by
    induction n with
    | zero => exact hl
    | succ n ih => exact deeper ih hl'
  obtain ⟨x,hx,hd⟩ := hall p
  rw [hd.zero] at hx
  obtain ⟨v,w,z,hf⟩ := hf
  have h := T.lie.smul_mem (-2 : ℂ)⁻¹ (T.comm hf
    (T.comm hf hx))
  simp only [Prod.smul_mk,bracket_zero,smul_zero,double_F,show E 0 1 = 1 from rfl,mul_one,
    inv_smul_smul₀ (show (-2 : ℂ) ≠ 0 by norm_num)] at h
  exact ⟨hx,h⟩

end Tangent
end PeriodDimension
