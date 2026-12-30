module

public import Adelic.RootOperators

@[expose] public section
noncomputable section
namespace Adelic
open Matrix

variable {p : ℕ} [Fact p.Prime] {I H F G : Type} [Group H] [Group F] [Group G]
  [TopologicalSpace H] {r : H →* F} {U : Layers r p (LieSpace p I)}
  [Fintype I] [DecidableEq I]

theorem invertible_intertwiner (hi : U.Irreducible) {M : Matrix I I (ZMod p)} (hn : M ≠ 0)
    (h : ∀ s x, ∃ y, U.act s (M *ᵥ x) = M *ᵥ y) : M.det ≠ 0 := by
  have hm : LinearMap.range M.mulVecLin = ⊤ := by
    have h' := hi (LinearMap.range M.mulVecLin) (by
      rintro s _ ⟨x,rfl⟩
      obtain ⟨y,hy⟩ := h s x
      exact ⟨y,hy.symm⟩)
    refine h'.resolve_left fun hb => hn ?_
    apply Matrix.mulVec_injective
    funext x
    rw [zero_mulVec]
    have hx : M.mulVecLin x ∈ LinearMap.range M.mulVecLin := ⟨x,rfl⟩
    rwa [hb,Submodule.mem_bot,mulVecLin_apply] at hx
  exact ((M.isUnit_iff_isUnit_det).mp
    (mulVec_surjective_iff_isUnit.mp (LinearMap.range_eq_top.mp hm))).ne_zero

/-- The two elementary valuation facts used for the fixed lattice are
clearing denominators by powers of a uniformizer and divisibility of
every entry of a matrix reducing to zero. -/
structure Model (U : Layers r p (LieSpace p I)) (ι : H →* G) where
  O : Type
  [ring : CommRing O]
  K : Type
  [field : Field K]
  j : O →+* K
  inj : Function.Injective j
  red : O →+* ZMod p
  π : O
  unif : red π = 0
  nz : j π ≠ 0
  clear : ∀ M : Matrix I I K, ∃ n : ℕ, ∃ N : Matrix I I O, j.mapMatrix N = j π ^ n • M
  divide : ∀ N : Matrix I I O, red.mapMatrix N = 0 → ∃ B : Matrix I I O, N = π • B
  adj : G →* Matrix I I K
  det : ∀ g, (adj g).det = 1
  integral : ∀ g, (∃ N : Matrix I I O, j.mapMatrix N = adj g) → g ∈ ι.range
  lift : H → Matrix I I O
  base : ∀ h, j.mapMatrix (lift h) = adj (ι h)
  reduction : ∀ h x, (red.mapMatrix (lift h)) *ᵥ x = U.act (r h) x

namespace Model
attribute [instance] ring field
variable {ι : H →* G} (D : Model U ι)

theorem faithful : Function.Injective (D.j.mapMatrix : Matrix I I D.O → Matrix I I D.K) := by
  intro A B he
  ext i j
  exact D.inj (congrArg (fun M => M i j) he)

theorem scales (c : D.O) (N : Matrix I I D.O) :
    D.j.mapMatrix (c • N) = D.j c • D.j.mapMatrix N := by
  ext i j
  exact D.j.map_mul _ _

theorem intertwines (g : G) (hn : ∀ h : H, ∃ b : H, ι h * g = g * ι b)
    (hs : Function.Surjective r) (N : Matrix I I D.O) (c : D.K)
    (he : D.j.mapMatrix N = c • D.adj g) (s : F) (x : LieSpace p I) :
    ∃ y, U.act s ((D.red.mapMatrix N) *ᵥ x) = D.red.mapMatrix N *ᵥ y := by
  obtain ⟨h,rfl⟩ := hs s
  obtain ⟨b,hb⟩ := hn h
  have hN : D.lift h * N = N * D.lift b := by
    apply D.faithful
    rw [map_mul,map_mul,he,D.base,D.base,mul_smul_comm,smul_mul_assoc,
      ← map_mul,← map_mul,hb]
  refine ⟨D.red.mapMatrix (D.lift b) *ᵥ x,?_⟩
  rw [← D.reduction,mulVec_mulVec,mulVec_mulVec,← map_mul,← map_mul,hN]

include D in
theorem preserves [Nonempty I] (g : G) (hn : ∀ h : H, ∃ b : H, ι h * g = g * ι b)
    (hs : Function.Surjective r) (hi : U.Irreducible) : g ∈ ι.range := by
  obtain ⟨n,h⟩ := D.clear (D.adj g)
  apply D.integral
  induction n with
  | zero => simpa only [pow_zero,one_smul] using h
  | succ n ih =>
    obtain ⟨N,he⟩ := h
    have hd : N.det = (D.π ^ (n+1)) ^ Fintype.card I := by
      apply D.inj
      rw [RingHom.map_det,he,det_smul,D.det,mul_one,map_pow,map_pow]
    have hz : D.red.mapMatrix N = 0 := by
      by_contra hne
      apply invertible_intertwiner hi hne (D.intertwines g hn hs N _ he)
      rw [← RingHom.map_det,hd,map_pow,map_pow,D.unif,zero_pow (by omega),
        zero_pow Fintype.card_pos.ne']
    obtain ⟨B,rfl⟩ := D.divide N hz
    rw [D.scales,pow_succ',mul_smul] at he
    exact ih ⟨B,smul_right_injective _ D.nz he⟩

end Model
end Adelic
