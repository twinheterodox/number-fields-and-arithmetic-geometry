module

public import OnoSums.Cocycle

@[expose] public section
noncomputable section
namespace OnoSums

def Tate : ℂ := ((2 : ℕ) : ℂ)*tau*Complex.I
theorem tate_ne : Tate ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero tau_ne) Complex.I_ne_zero

def cmBase (Ω : ℂ) := Tate / Ω^2

namespace Frame

theorem determinant (F : Frame) : F.period.det = -2 * F.p * F.q * F.t := by
  simp [period,Matrix.det_fin_two]
  ring

/-- The alternating comparison supplies the two pairing matrices.
Both entries of the holomorphic column are read from the same cocycle. -/
structure CMData (F : Frame) (Ω : ℂ) (l : ℕ) : Prop where
  nonzero : Ω ≠ 0
  pairing : ∃ a b : A, a ≠ 0 ∧ (a:ℂ) * F.period.det = (b:ℂ) * Tate^l
  cocycle : ∃ (r : ℕ) (P : Paths r Ω), l = r+1 ∧ P.coordinate F.p ∧ P.coordinate F.q

theorem cm_scale {Ω : ℂ} {l : ℕ} {F : Frame} (d : F.CMData Ω l) :
    ∃ m : A, m ≠ 0 ∧ F.t = (m : ℂ) * cmBase Ω ^ l := by
  obtain ⟨r,P,rfl,hp,hq⟩ := d.cocycle
  obtain ⟨a,b,ha,he⟩ := d.pairing
  obtain ⟨u,hu⟩ := P.column d.nonzero hp
  obtain ⟨v,hv⟩ := P.column d.nonzero hq
  have hu' : (u : ℂ) ≠ 0 := fun h => F.hp (by rw [hu,h,zero_mul])
  have hv' : (v : ℂ) ≠ 0 := fun h => F.hq (by rw [hv,h,zero_mul])
  have ha' : (a : ℂ) ≠ 0 := fun h => ha (Subtype.ext h)
  have hΩ := d.nonzero
  let m : A := b / (a * (-2) * u * v)
  have ht : F.t = (m : ℂ) * cmBase Ω ^ (r+1) := by
    rw [determinant,hu,hv] at he
    change F.t = (b:ℂ) / ((a:ℂ) * -((2:A):ℂ) * (u:ℂ) * (v:ℂ)) * (Tate / Ω^2)^(r+1)
    rw [show ((2:A):ℂ) = 2 from map_ofNat (algebraMap A ℂ) 2,div_pow,← pow_mul,
      Nat.mul_comm 2, pow_mul]
    field_simp
    linear_combination -he
  exact ⟨m,fun h => F.ht (by rw [ht,h]; simp),ht⟩

end Frame
end OnoSums
