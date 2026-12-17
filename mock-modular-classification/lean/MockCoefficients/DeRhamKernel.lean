module

public import MockCoefficients.PrimitiveGrowth
public import MockCoefficients.CuspDirect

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


open Jet Coordinates
variable {r : ℕ} {P H : ℂ → ℂ}

theorem bol_row (hp : Weak N (-(r:ℤ)) (restrictH P)) (i : ℤ) :
    rows N (restrictH (bol r P)) i = ((i:ℂ)/N)^(r+1) * rows N (restrictH P) i := by
  obtain ⟨d,hd⟩ := clear_weak hp
  let j := d+i.natAbs
  let n := (i+j).toNat
  have hn : (n:ℤ)-j = i := by unfold n j; omega
  have he := hd j (Nat.le_add_right _ _)
  have hx := ((of_expansion he).bol r).coeff n
  rw [entry_rows ((of_expansion he).bol r).expansion,entry_rows he,hn] at hx
  have he' : (n:ℂ)-j = i := by exact_mod_cast hn
  rw [he',Complex.ofReal_natCast] at hx
  exact hx

theorem weak_primitive_bol (hp : Weak N (-(r:ℤ)) (restrictH P)) (hs : WithShadow r P 0) :
    Weak N ((r+2:ℕ):ℤ) (restrictH (bol r P)) := by
  refine ⟨fun γ hγ => hs.bol_modular (hp.fixed _ hγ),
    restrict_holo (fun _ hu => hs.bol_holo hu),fun γ => ?_⟩
  have hw := hp.slash γ
  rw [← acted_eq] at hw
  obtain ⟨d,hd⟩ := clear_weak hw
  rw [← hs.bol_slash]
  exact expands_of_clear (((of_expansion (hd d le_rfl)).bol r).expansion)

theorem lift_holo (h : MDiff f) (u : ℂ) (hu : u ∈ upper) :
    DifferentiableAt ℂ (f ∘ ofComplex) u :=
  UpperHalfPlane.mdifferentiableAt_iff.mp (h ⟨u,hu⟩)

omit [NeZero N] in
theorem class_zero_of_bol (hs : WithShadow r P 0)
    (hi : Modular.InvAt (-(r:ℤ)) (Gamma1 N) (restrictH P)) :
    classAt (Gamma1 N) r (restrictH (bol r P)) = 0 := by
  rw [classAt_restrict,hs.comparison (Γ := Gamma1 N) hi]
  have hz : antiDifferential r 0 = 0 := by funext x u v; simp [antiDifferential]
  rw [antiClass,hz,map_zero,smul_zero]

/-- At Γ₁(N) the kernel on forms of the second kind is exactly the
Bol image of weakly holomorphic forms, in all integral weights. -/
theorem Essential.kernel (hf : Essential N ((r+2:ℕ):ℤ) f) :
    classAt (Gamma1 N) r f = 0 ↔
      ∃ p : ℍ → ℂ, Weak N (-(r:ℤ)) p ∧ Modular.InvAt (-(r:ℤ)) (Gamma1 N) p ∧
        ∀ i : ℤ, rows N f i = ((i:ℂ)/N)^(r+1) * rows N p i := by
  constructor
  · intro he
    let H := f ∘ ofComplex
    have hx : restrictH H = f := extension_restrict f
    have hy : Essential N ((r+2:ℕ):ℤ) (restrictH H) := hx.symm ▸ hf
    have hz : rows N (restrictH H) 0 = 0 := by
      simpa only [SlashAction.slash_one] using hy.constant 1
    obtain ⟨P,_,_,_,hs⟩ := zero_residue_solution hy.weak hz
    have hk : bolForm r H + antiForm r 0 ∈ exactForms (Gamma1 N) r := by
      rw [show antiForm r 0 = 0 by funext x u v; simp [antiForm],add_zero,
        ← Submodule.Quotient.mk_eq_zero,← Submodule.mkQ_apply,bolForm_class,
        show holClass (Gamma1 N) r H = 0 from he,smul_zero]
    obtain ⟨S,ht,hd⟩ := hk
    obtain ⟨p,hp,ha⟩ := hs.diagonal ht.poly ht.diff hd
    let U := fun u => S u u
    have hu : Solution r U H 0 := hs.polynomial hp ha
    have hi : Modular.InvAt (-(r:ℤ)) (Gamma1 N) (restrictH U) := ht.diagonal
    have hw := weak_primitive hy hu hi
    have hb : restrictH (bol r U) = f :=
      (show restrictH (bol r U) = restrictH H from funext fun z => hu.derivative _ z.im_pos).trans hx
    refine ⟨_,hw,hi,fun i => ?_⟩
    rw [← hb,bol_row hw]
  · rintro ⟨p,hp,hi,he⟩
    let U := p ∘ ofComplex
    have hu : restrictH U = p := extension_restrict p
    have hw : Weak N (-(r:ℤ)) (restrictH U) := hu.symm ▸ hp
    have hs := holo_shadow r (lift_holo hp.holo)
    have hb : f = restrictH (bol r U) := by
      apply row_ext hf.weak (weak_primitive_bol hw hs)
      funext i
      rw [bol_row hw,hu,he]
    rw [hb]
    exact class_zero_of_bol hs (by rwa [hu])

end Arithmetic
end MockCoefficients
