module

public import OnoSums.Classification

@[expose] public section
noncomputable section
namespace OnoSums.PlaneData
open Filter Topology

variable {I : Type} {d : PlaneData I}

/-- At zero, q approaches 1 and every cusp form tends to zero. -/
structure AtZero (d : PlaneData I) where
  q : ℕ → ℂ
  limit : Tendsto q atTop (𝓝 1)
  U : ℕ → I → ℂ
  expansion : ∀ l i, HasSum (fun n : ℕ+ => (d.u n i : ℂ) * q l ^ (n:ℕ)) (U l i)
  vanishing : ∀ i, Tendsto (fun l => U l i) atTop (𝓝 0)

/-- At infinity q tends to zero. At its image by the matrix with
bottom row (N,1), r tends to a root of unity. The inverse automorphy
factor v tends to zero. H is split into its pole and its regular tail. -/
structure AtPole (d : PlaneData I) (m : ℕ+) where
  q : ℕ → ℂ
  r : ℕ → ℂ
  v : ℕ → ℂ
  z : ℂ
  nz : z ≠ 0
  punctured : ∀ l, q l ≠ 0
  infinity : Tendsto q atTop (𝓝 0)
  limit : Tendsto r atTop (𝓝 z)
  weight : Tendsto v atTop (𝓝 0)
  U : ℕ → I → ℂ
  H : ℕ → ℂ
  tail : ℕ → ℂ
  vanish : ∀ i, Tendsto (fun l => U l i) atTop (𝓝 0)
  regular : Tendsto tail atTop (𝓝 0)
  cusp : ∀ l i, HasSum (fun n : ℕ+ => (d.u n i : ℂ) * r l ^ (n:ℕ) * v l) (U l i)
  expansion : ∀ l, HasSum (fun n : ℕ+ => (d.H m n : ℂ) * r l ^ (n:ℕ)) (H l)
  modular : ∀ l, ((r l ^ (m:ℕ))⁻¹ + H l) * v l = (q l ^ (m:ℕ))⁻¹ + tail l

theorem at_zero (P : AtZero d) (m : ℕ+) : Boundary d.u (d.extra .ordinary m) := by
  refine ⟨fun l n => P.q l ^ (n:ℕ),P.U,fun l => -(P.q l ^ (m:ℕ)),-1,
    neg_ne_zero.mpr one_ne_zero,P.expansion,?_,P.vanishing,?_⟩
  · intro l
    have hh := hasSum_ite_eq m (-(P.q l ^ (m:ℕ)))
    convert hh using 1
    funext n
    by_cases h : m = n <;> simp [extra,offset,h,eq_comm]
  · simpa using (P.limit.pow (m:ℕ)).neg

theorem at_pole {m : ℕ+} (P : AtPole d m) : Boundary d.u (d.extra .modified m) := by
  let w (l : ℕ) := P.q l ^ (m:ℕ)
  have hw : Tendsto w atTop (𝓝 0) := by
    simpa [w,zero_pow m.prop.ne'] using P.infinity.pow (m:ℕ)
  refine ⟨fun l n => P.r l ^ (n:ℕ) * P.v l * w l,fun l i => P.U l i * w l,
    fun l => P.H l * P.v l * w l,1,one_ne_zero,?_,?_,?_,?_⟩
  · intro l i
    simpa only [mul_assoc] using (P.cusp l i).mul_right (w l)
  · intro l
    simpa [extra,offset,mul_assoc] using ((P.expansion l).mul_right (P.v l)).mul_right (w l)
  · intro i
    simpa using (P.vanish i).mul hw
  · have h : (fun l => P.H l * P.v l * w l) =
        fun l => 1 + P.tail l * w l - (P.r l ^ (m:ℕ))⁻¹ * P.v l * w l := by
      funext l
      have he := P.modular l
      rw [add_mul] at he
      have hn : w l ≠ 0 := pow_ne_zero _ (P.punctured l)
      rw [eq_sub_of_add_eq' he,sub_mul,add_mul,show P.q l ^ (m:ℕ) = w l from rfl,inv_mul_cancel₀ hn]
    rw [h]
    have hr := (P.limit.pow (m:ℕ)).inv₀ (pow_ne_zero _ P.nz)
    simpa using ((P.regular.mul hw).const_add 1).sub ((hr.mul P.weight).mul hw)

end OnoSums.PlaneData
