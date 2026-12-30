module

public import Adelic.Envelope

@[expose] public section
noncomputable section
namespace Adelic
open Subgroup

variable {w : Weights} {L R : ℕ} {v : Above L} {F A V : Type} [Group F] [Group A]
  [AddCommGroup V] [Module (Residue v) V]

theorem RootData.Separating.change {Z : RootData w v F} {g : F} (h : Z.Separating g)
    {t : Eval (Lattice v.val.kind) (Residue v)}
    (he : Z.eig g = listValues (fun i => wt t (w v.val.kind i))) :
    Separates (w v.val.kind) t := by
  obtain ⟨u,hu,hg⟩ := h
  obtain ⟨e,hh⟩ := relabel _ _ (he.symm.trans hg)
  have step : ∀ i j, wt t (w v.val.kind i) = wt t (w v.val.kind j) →
      w v.val.kind (e i) = w v.val.kind (e j) :=
    fun i j hij => hu _ _ ((hh i).trans (hij.trans (hh j).symm))
  intro i j hij
  exact reflect (e.prodCongr e) (fun b => w v.val.kind b.1 = w v.val.kind b.2)
    (fun b hb => step b.1 b.2 (congrArg (wt t) hb)) (i,j) (step i j hij)

/-- Standard point-group facts for the ambient simple algebraic group.
Connected and closed refer to the reduced algebraic subgroups over the
algebraic closure. The orbit estimate uses the full centralizer as
an upper bound for the stabilizer in a Borel. -/
structure Geometry (Z : RootData w v F) (C : Curves v.val.p F (Residue v) A)
    (V : Type) [AddCommGroup V] [Module (Residue v) V] where
  adj : C.G →* (V ≃ₗ[Residue v] V)
  closed : Subgroup C.G → Prop
  connected : Subgroup C.G → Prop
  maximal : Subgroup C.G → Prop
  isBorel : Borel C.G (Residue v) v.val.kind.rank → Prop
  lie : Subgroup C.G → Submodule (Residue v) V
  dimension : Subgroup C.G → ℕ
  central : C.G → ℕ
  envelope : ∀ Γ, C.generated Γ ≤ C.G → closed (C.envelope Γ) ∧ connected (C.envelope Γ)
  dim_zero : ∀ J, closed J → connected J → dimension J = 0 → J = ⊥
  smooth : ∀ J, closed J → dimension J = Module.finrank (Residue v) (lie J)
  ambient : Module.finrank (Residue v) V = dimension ⊤
  strict : ∀ J, closed J → J ≠ ⊤ → dimension J < dimension ⊤
  normalizes : ∀ J, closed J → normalizer (J : Set C.G) ≤ stabilizes adj (lie J)
  simple : ∀ W, stabilizes adj W = ⊤ → W = ⊥ ∨ W = ⊤
  stabilizer : ∀ W, closed (stabilizes adj W)
  decompose : ∀ s : F, ∃ (T : Subgroup C.G) (t : Eval (Lattice v.val.kind) (Residue v)),
    maximal T ∧ Z.eig s = listValues (fun i => wt t (w v.val.kind i)) ∧
    Nonempty (Diagonalizes adj (w v.val.kind) (C.i s) t T)
  common : ∀ D, closed D → ∀ T, maximal T → T ≤ D →
    ∀ J, connected J → J ≤ D → ∀ x ∈ J, x^v.val.p = 1 →
    ∃ B, isBorel B ∧ B.T ≤ D ∧ x ∈ B.U
  orbit : ∀ B, isBorel B → ∀ x : B.U,
    B.ambient + v.val.kind.rank ≤ B.dimension x + central x.val
  parabolic : ∀ D, closed D → D ≠ ⊤ → ∀ B, isBorel B → B.T ⊔ B.U ≤ D →
    Z.parabolic (D.comap C.i)

namespace Geometry
variable {Z : RootData w v F} {C : Curves v.val.p F (Residue v) A} (Y : Geometry Z C V)

theorem fullLie {J : Subgroup C.G} (hc : Y.closed J) (hj : Y.connected J) (hn : J ≠ ⊥)
    (h : stabilizes Y.adj (Y.lie J) = ⊤) : J = ⊤ := by
  have he := Y.smooth J hc
  rcases Y.simple _ h with hb|ht
  · rw [hb,finrank_bot] at he
    exact (hn (Y.dim_zero J hc hj he)).elim
  · rw [ht,finrank_top,Y.ambient] at he
    exact of_not_not fun hne => (Y.strict J hc hne).ne he

theorem detect [IsSimpleGroup F] (hn : C.Nori) (Γ : Subgroup F)
    (u : F) (hu : u ∈ Γ) (hp : orderOf u = v.val.p)
    (hr : Y.central (C.i u) = v.val.kind.rank)
    (hs : ∃ s ∈ Γ, Z.Separating s) (hf : Z.Free Γ) : Γ = ⊤ := by
  let J := C.envelope Γ
  let D := stabilizes Y.adj (Y.lie J)
  have hpow : u^v.val.p = 1 := by rw [← hp,pow_orderOf_eq_one]
  have hmem : C.i u ∈ J := C.member hu hpow
  have hne : J ≠ ⊥ := by
    intro he
    rw [he,mem_bot,← map_one C.i] at hmem
    exact v.val.prime.ne_one (hp.symm.trans (orderOf_eq_one_iff.mpr (C.inj hmem)))
  obtain ⟨hc,hj⟩ := Y.envelope Γ (C.inside Γ)
  have hd : Γ.map C.i ≤ D := (C.normalized Γ).trans (Y.normalizes J hc)
  have hJ : J ≤ D := J.le_normalizer.trans (Y.normalizes J hc)
  obtain ⟨s,hg,hs⟩ := hs
  obtain ⟨T,t,ht,he,⟨d⟩⟩ := Y.decompose s
  have hT : T ≤ D := d.preserve (hs.change he) (hd (mem_map_of_mem C.i hg))
  have hcl : Y.closed D := Y.stabilizer _
  obtain ⟨B,hB,hBT,hBU⟩ := Y.common D hcl T ht hT J hj hJ (C.i u) hmem
    (by rw [← map_pow,hpow,map_one])
  let x : B.U := ⟨C.i u,hBU⟩
  have hor := Y.orbit B hB x
  rw [show x.val = C.i u from rfl,hr] at hor
  have hb := B.enlarge D hBT x (hJ hmem) (Nat.le_of_add_le_add_right hor)
  have heq : D = ⊤ := of_not_not fun hne' =>
    hf _ (Y.parabolic D hcl hne' B hB hb) (map_le_iff_le_comap.mp hd)
  exact C.full hn hp (Y.fullLie hc hj hne heq)

end Geometry
end Adelic
