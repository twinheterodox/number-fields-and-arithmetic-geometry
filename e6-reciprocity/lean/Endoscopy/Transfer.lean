module

public import Endoscopy.Determinant

@[expose] public section
noncomputable section
namespace Endoscopy
open Finset

/-- One chamber with its own half length, not the one on G.
Volumes relative to that of the pro-unipotent Iwahori. -/
structure Tube where
  k : ℕ
  large : 1 < k
  a : ℕ
  volume : ℕ
  index : ℕ
  jacobian : volume = k^(2*a)
  iwahori : index = (k^a)^2
  covers : Prop
  openComplement : ¬covers → volume < index
  angular : ℂ
  raw : ℂ
  transporter : covers → raw = ((k : ℂ)^a)⁻¹ * angular
  coinv : ℂ
  jacquet : ℂ
  modulus : jacquet = (k : ℂ)^a * coinv
  avg : ℂ
  /-- The trace on the kernel of passage to coinvariants, and
  the trace on the cokernel in the fixed angular component. -/
  kernel : ℂ
  cokernel : ℂ
  exactTrace : avg + cokernel = coinv + kernel
  /-- The angular kernel and cokernel over the complex numbers.
  Nonzero trace would give a nonzero eigenvalue in finite dimension. -/
  defect : Bool → Type
  zero : ∀ b, defect b
  action : ∀ b, defect b → defect b
  eigen : ∀ b, (if b then kernel else cokernel) ≠ 0 →
    ∃ x, ∀ n : ℕ, (action b)^[n] x ≠ zero b
  /-- On the kernel use contraction on a finite sum of differences.
  On the cokernel use a smooth lift fixed by the opposite radical
  after sufficiently many translations. -/
  differences : ∀ x, ∃ n : ℕ, (action true)^[n] x = zero true
  smooth : ∀ x, ∃ n : ℕ, (action false)^[n] x = zero false

def Tube.matches (v : Tube) : Prop :=
  v.covers ∧ (v.k : ℂ)^v.a * v.raw = v.angular ∧
    ((v.k : ℂ)^v.a)⁻¹ * v.index * v.avg = v.jacquet

theorem Tube.normalize (v : Tube) : v.matches := by
  have h : v.covers := by
    by_contra ne
    have eq := v.openComplement ne
    rw [v.jacobian,v.iwahori,mul_comm,pow_mul] at eq
    exact lt_irrefl _ eq
  have nz : (v.k : ℂ)^v.a ≠ 0 := pow_ne_zero _ (by exact_mod_cast (show v.k ≠ 0 by
    have := v.large
    omega))
  have hn : v.kernel = 0 := by
    by_contra ne
    obtain ⟨x,hx⟩ := v.eigen true ne
    obtain ⟨n,en⟩ := v.differences x
    exact hx n en
  have hm : v.cokernel = 0 := by
    by_contra ne
    obtain ⟨x,hx⟩ := v.eigen false ne
    obtain ⟨n,en⟩ := v.smooth x
    exact hx n en
  have e := v.exactTrace
  rw [hn,hm,add_zero,add_zero] at e
  refine ⟨h,by rw [v.transporter h,← mul_assoc,mul_inv_cancel₀ nz,one_mul],?_⟩
  rw [v.iwahori,Nat.cast_pow,Nat.cast_pow,sq,← mul_assoc,inv_mul_cancel₀ nz,
    one_mul,e,v.modulus]

/-- Unaveraged ordinary stabilization at spectral norm zero.
Terms indexed by the transported defining element, or its
restriction to the group of adjoint translates. -/
structure Arthur (u : Cube) (g : Cell → Cell → Test) (x : Cell → Test) where
  localData : Lattice → ℕ → Tube
  major : Cell → Cell → Test
  minor : Cell → Test
  phase : ℂ
  unit : phase * star phase = 1
  centres : ℕ × ℕ
  orders : centres = (1,3)
  outer : ℕ
  connected : outer = 1
  transfer : ∀ t ≥ (1 : Lattice), (∀ k, (localData t k).matches) →
    major 1 0 t = (centres.1 : ℂ) / (centres.2 * (outer : ℂ)) * (phase * minor 0 t)
  leviG : Cell → Cell → Test
  leviX : Cell → Test
  parabolic : Cell → Cell → Prop
  induced : ∀ i j, ¬parabolic i j
  vanishG : ∀ i j t, leviG i j t ≠ 0 → parabolic i j
  vanishX : ∀ j t, leviX j t ≠ 0 → ∃ i, parabolic i j
  kvG : ∀ t ≥ (1 : Lattice), (∀ k, (localData t k).matches) → ∀ i j,
    g i j t + leviG i j t = ∑ a, ∑ b, invPair u.z i a * invPair u.z j b * major a b t
  kvX : ∀ t ≥ (1 : Lattice), (∀ k, (localData t k).matches) → ∀ j,
    x j t + leviX j t = ∑ k, invPair u.z j k * minor k t

def Arthur.apply {u : Cube} {g : Cell → Cell → Test} {x : Cell → Test}
    (a : Arthur u g x) : Stabilization u g x where
  stable := a.major
  minor := a.minor
  phase := a.phase
  norm := a.unit
  ambient t ht i j := by
    have h := a.kvG t ht (fun k => (a.localData t k).normalize) i j
    have hz : a.leviG i j t = 0 := Classical.byContradiction (fun ne => a.induced i j (a.vanishG i j t ne))
    rw [hz,add_zero] at h
    exact h
  scalar t ht := by
    rw [a.transfer t ht (fun k => (a.localData t k).normalize),a.orders,a.connected]
    norm_num
    ring
  proper t ht j := by
    have h := a.kvX t ht (fun k => (a.localData t k).normalize) j
    have hz : a.leviX j t = 0 := by
      by_contra ne
      obtain ⟨i,hi⟩ := a.vanishX j t ne
      exact a.induced i j hi
    rwa [hz,add_zero] at h

end Endoscopy
