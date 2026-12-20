module

public import OnoSums.Axes

@[expose] public section
noncomputable section
namespace OnoSums

def represents (m : Mat 2) (x : ℂˣ) := ∃ c : ℂ, c ≠ 0 ∧ m = c • axis x

theorem represents.unique {m : Mat 2} {x y : ℂˣ} (hx : represents m x)
    (hy : represents m y) : x = y := by
  obtain ⟨c,hc,rfl⟩ := hx
  obtain ⟨d,_,he⟩ := hy
  have hh : c = d := by simpa [axis] using congrArg (fun g : Mat 2 => g 0 0) he
  subst d
  apply Units.ext
  apply mul_left_cancel₀ hc
  simpa [axis] using congrArg (fun g : Mat 2 => g 1 1) he

theorem represents.mul {m n : Mat 2} {x y : ℂˣ} (hx : represents m x)
    (hy : represents n y) : represents (m*n) (x*y) := by
  obtain ⟨c,hc,rfl⟩ := hx
  obtain ⟨d,hd,rfl⟩ := hy
  refine ⟨c*d,mul_ne_zero hc hd,?_⟩
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,axis]
  ring

theorem represents.scale {m : Mat 2} {x : ℂˣ} (hx : represents m x) {a : ℂ} (ha : a ≠ 0) :
    represents (a • m) x := by
  obtain ⟨c,hc,rfl⟩ := hx
  exact ⟨a*c,mul_ne_zero ha hc,by rw [smul_smul]⟩

variable {Γ : Type} [Group Γ]

def matchesAxis (m : Γ → Mat 2) (q : Γ →* ℂˣ) := ∀ g, represents (m g) (q g)

theorem ratio_exists (m : Γ → Mat 2) (hd : ∀ g, (m g).det ≠ 0)
    (hm : ∀ g h, m (g*h) = m g * m h) (ha : ∀ g, m g 0 1 = 0 ∧ m g 1 0 = 0) :
    ∃ q : Γ →* ℂˣ, matchesAxis m q := by
  choose r c hc he using fun g => to_axis (m g) (hd g) (ha g)
  have hr (g) : represents (m g) (r g) :=
    ⟨_,inv_ne_zero (hc g),by rw [he,inv_smul_smul₀ (hc g)]⟩
  have hh (g h) : r (g*h) = r g * r h := by
    apply (hr _).unique
    rw [hm]
    exact (hr _).mul (hr _)
  refine ⟨⟨⟨r,?_⟩,hh⟩,hr⟩
  exact mul_left_cancel (show r 1 * r 1 = r 1 * 1 by rw [← hh,one_mul,mul_one])

end OnoSums
