module

public import MockCoefficients.RowFrame

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Arcs Jet Monodromy
open scoped Matrix MatrixGroups

variable {D : Change → ℂ} {r s t m n : ℕ} {f h : Change → ℂ}

def mono (D : Change → ℂ) (a b j : ℕ) (g : Change) :=
  (g 1 0:ℂ)^a * (g 1 1:ℂ)^b * D g ^ j

def pieces (r : ℕ) (D : Change → ℂ) (s m : ℕ) : Set (Change → ℂ) :=
  {f | ∃ a b j : ℕ, a+b+r*j = s ∧ j ≤ m ∧ mono D a b j = f}

def Weighted (r : ℕ) (D : Change → ℂ) (s m : ℕ) (f : Change → ℂ) :=
  f ∈ Submodule.span ℂ (pieces r D s m)

theorem Weighted.add (hf : Weighted r D s m f) (hh : Weighted r D s m h) :
    Weighted r D s m (fun g => f g + h g) :=
  Submodule.add_mem _ hf hh

theorem Weighted.scale (hf : Weighted r D s m f) (c : ℂ) :
    Weighted r D s m (fun g => c * f g) :=
  Submodule.smul_mem _ c hf

theorem Weighted.raise (hf : Weighted r D s m f) (hm : m ≤ n) :
    Weighted r D s n f := by
  apply Submodule.span_mono _ hf
  rintro _ ⟨a,b,j,he,hj,rfl⟩
  exact ⟨a,b,j,he,hj.trans hm,rfl⟩

theorem pieces_mul (hf : f ∈ pieces r D s m) (hh : h ∈ pieces r D t n) :
    f*h ∈ pieces r D (s+t) (m+n) := by
  obtain ⟨a,b,j,he,hj,rfl⟩ := hf
  obtain ⟨u,v,k,hd,hk,rfl⟩ := hh
  refine ⟨a+u,b+v,j+k,by rw [← he,← hd,Nat.mul_add]; omega,Nat.add_le_add hj hk,?_⟩
  funext g
  simp only [mono,Pi.mul_apply,pow_add]
  ring

theorem Weighted.mul (hf : Weighted r D s m f) (hh : Weighted r D t n h) :
    Weighted r D (s+t) (m+n) (fun g => f g * h g) := by
  unfold Weighted at *
  change f*h ∈ _
  induction hf using Submodule.span_induction with
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ hi hj => rw [add_mul]; exact Submodule.add_mem _ hi hj
  | smul c _ _ hi => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hi
  | mem x hx =>
    induction hh using Submodule.span_induction with
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ hi hj => rw [mul_add]; exact Submodule.add_mem _ hi hj
    | smul c _ _ hi => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hi
    | mem y hy => exact Submodule.subset_span (pieces_mul hx hy)

theorem unit_weight (r : ℕ) (D : Change → ℂ) :
    Weighted r D 0 0 (fun _ => 1) :=
  Submodule.subset_span ⟨0,0,0,by simp,le_rfl,by funext g; simp [mono]⟩

theorem Weighted.pow (hf : Weighted r D s m f) (a : ℕ) :
    Weighted r D (s*a) (m*a) (fun g => f g^a) := by
  induction a with
  | zero => simpa using unit_weight r D
  | succ a ih =>
    simp only [Nat.mul_succ,pow_succ]
    exact ih.mul hf

end Wronskian
end MockCoefficients
