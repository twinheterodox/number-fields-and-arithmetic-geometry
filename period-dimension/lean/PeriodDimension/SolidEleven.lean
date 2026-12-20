module

public import PeriodDimension.Height

@[expose] public section
noncomputable section
namespace PeriodDimension
open MeasureTheory Set Real MvPolynomial

def region11 : Set (ℝ × Point 10) :=
  {p | p.1 ∈ Icc 0 1 ∧ p.2.1 ∈ cube 10 ∧ p.2.2 ∈ Icc 0 cap ∧
    p.2.2^2 * denominator p.1 p.2.1 ≤ numerator p.1 p.2.1 ^ 2}

def solid11 : Set (Point 11) :=
  {p | (p.1 0,(fun i : Fin 10 => p.1 i.succ),p.2) ∈ region11}

theorem compact_region11 : IsCompact region11 := by
  have hc : IsCompact (cube 10) := isCompact_univ_pi (fun _ => isCompact_Icc)
  have h : IsClosed {p : ℝ × Point 10 |
      p.2.2^2 * denominator p.1 p.2.1 ≤ numerator p.1 p.2.1 ^ 2} := by
    unfold denominator numerator rad
    apply isClosed_le <;> fun_prop
  convert
    ((isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod
    (hc.prod (isCompact_Icc (a:=(0:ℝ)) (b:=cap)))).inter_right h using 1
  ext x
  simp only [region11,mem_inter_iff,mem_prod,mem_ofPred_eq,and_assoc]

theorem compact11 : IsCompact solid11 := by
  let f : ℝ × Point 10 → Point 11 := fun x => (Fin.cons x.1 x.2.1,x.2.2)
  have hc : Continuous f := by
    refine Continuous.prodMk (continuous_pi ?_) (by fun_prop)
    intro i
    cases i using Fin.cases <;> simp <;> fun_prop
  have eq : solid11 = f '' region11 := by
    ext ⟨x,t⟩
    constructor
    · intro h
      refine ⟨(x 0,(fun i => x i.succ,t)),h,?_⟩
      exact Prod.ext (by funext i; cases i using Fin.cases <;> simp [f]) rfl
    · rintro ⟨⟨a,x,t⟩,h,he⟩
      rw [← he]
      simpa [solid11,f] using h
  rw [eq]
  exact compact_region11.image hc

theorem semi11 : semi solid11 := by
  classical
  let lo : Fin 11 → MvPolynomial (Option (Fin 11)) RealAlg := fun i => -X (some i)
  let hi : Fin 11 → MvPolynomial (Option (Fin 11)) RealAlg := fun i => X (some i)-1
  let T : MvPolynomial (Option (Fin 11)) RealAlg := X (some 0)
  let U : Fin 10 → MvPolynomial (Option (Fin 11)) RealAlg := fun i => X (some i.succ)
  let Z : MvPolynomial (Option (Fin 11)) RealAlg := X none
  let c : RealAlg := 8192 / (10:ℕ).factorial
  let top := Z^2 * (∏ i, (2-U i^10)*(1-(1-T)*(1-U i^10)^2)) -
    (C c * T * (1-T) * ∏ i, (10*U i^4))^2
  let S := Finset.univ.image lo ∪ (Finset.univ.image hi ∪ {-Z, Z-C c*10^10, top})
  have e (p : Point 11) :
      p ∈ solid11 ↔ ∀ q ∈ S, aeval (coord p) q ≤ (0:ℝ) := by
    have he : (algebraMap RealAlg ℝ) c = constant11 := by
      unfold c constant11
      rw [map_div₀,map_ofNat,map_natCast]
    simp only [S,Finset.forall_mem_union,Finset.forall_mem_image]
    simp [lo,hi,top,T,U,Z,he,coord,solid11,region11,cap,cube,denominator,numerator,rad,
      mem_Icc,Pi.le_def,and_assoc,Fin.forall_fin_succ (n:=10)]
    tauto
  refine ⟨S,fun x y h => (e x).trans (Iff.trans ?_ (e y).symm)⟩
  exact forall_congr' fun i => forall_congr' (h i)

end PeriodDimension
