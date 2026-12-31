module

public import Integrands.Model

@[expose] public section
noncomputable section
namespace Integrands
open Set Submodule
variable {m q : ℕ} {pg : ℕ → ℕ} {c : Finset ℕ}

theorem least (H : Ideals m) (i : Fin m) :
    ∃ a, H.ideal a ∧ hit H a i ∧ H.comm a a = a ∧
      ∀ b, H.ideal b → hit H b i → a ⊆ b := by
  classical
  have ex : ∃ n, ∃ a, H.ideal a ∧ hit H a i ∧ H.rank a = n := by
    obtain ⟨x,hx⟩ := H.onto i
    exact ⟨_,univ,H.full,⟨x,mem_univ _,hx⟩,rfl⟩
  obtain ⟨a,ha,hi,hr⟩ := Nat.find_spec ex
  have fix : ∀ b, H.ideal b → hit H b i → H.comm a b = a := by
    intro b hb h
    obtain ⟨hc,sub⟩ := H.bracket a b ha hb
    exact H.strict _ _ hc ha (fun _ hx => (sub hx).1)
      (hr.trans_le (Nat.find_min' ex ⟨_,hc,H.simple a b i ha hb hi h,rfl⟩))
  refine ⟨a,ha,hi,fix a ha hi,fun b hb h x hx => ?_⟩
  exact ((H.bracket a b ha hb).2 (show x ∈ H.comm a b by rwa [fix b hb h])).2

theorem seen (J : Kernel m q pg c) (i : Fin m) (h : ¬ hit J.H J.K i) :
    ∃ u ∈ J.types, ¬ hit J.H (J.piece u).ker i := by
  obtain ⟨a,ha,⟨x,hx,hp⟩,perf,small⟩ := least J.H i
  by_contra! none
  obtain ⟨n,hn⟩ := J.triangular a ha fun u hu =>
    small _ (J.piece u).normal (none u hu)
  have fixed : ∀ k : ℕ, Nat.rec a (fun _ b => J.H.comm b b) k = a := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change J.H.comm (Nat.rec a (fun _ b => J.H.comm b b) k)
        (Nat.rec a (fun _ b => J.H.comm b b) k) = a
      rw [ih,perf]
  rw [fixed n] at hn
  exact h ⟨x,hn hx,hp⟩

theorem distinct {H : Ideals m} (U : Piece m q H) (hq : 0 < q)
    (i j : Fin m) (hi : ¬ hit H U.ker i) (hj : ¬ hit H U.ker j) : i = j := by
  by_contra ne
  obtain ⟨_,⟨f,hf,nf⟩,_⟩ := U.adjoint _ hi
  have sub : span ℂ {v | ∃ g ∈ U.image j, ∃ w, g w = v} ≤ LinearMap.ker f := by
    apply span_le.mpr
    rintro _ ⟨g,hg,w,rfl⟩
    have van : f * g = 0 := by
      by_contra hn
      have := U.tensor i j ne hi hj f hf g hg hn
      have := U.top
      omega
    exact DFunLike.congr_fun van w
  rw [(U.adjoint _ hj).2.2] at sub
  exact nf (LinearMap.ext fun w => sub (mem_top : w ∈ (⊤ : Submodule ℂ (Fin U.dim → ℂ))))

open scoped Classical
theorem missing (J : Kernel m q pg c) (hq : 2 ≤ q) :
    (Finset.univ.filter (fun i => ¬ hit J.H J.K i) |>.card) ≤ ∑ a ∈ c, pg a := by
  classical
  let B := Finset.univ.filter (fun i => ¬ hit J.H J.K i)
  choose u hu hn using fun i : B => seen J i (Finset.mem_filter.mp i.property).2
  have incl : ∀ i : B, u i ∈ c.biUnion J.slots := by
    intro i
    have h := ((J.piece (u i)).adjoint _ (hn i)).1
    have ht := (J.piece (u i)).top
    refine Finset.mem_biUnion.mpr (J.source _ (hu i) (fun h' => ?_) (by omega) (by omega))
    have := (J.piece (u i)).narrow h'
    omega
  let f : B → ↥(c.biUnion J.slots) := fun i => ⟨u i,incl i⟩
  have inj : Function.Injective f := by
    intro i j eq
    have e : u i = u j := congrArg Subtype.val eq
    exact Subtype.ext (distinct (J.piece (u i)) (by omega) i j (hn i) (by rw [e]; exact hn j))
  have le := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe] at le
  exact le.trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum J.degree))

theorem survives (J : Kernel m q pg c) (hq : 2 ≤ q) (h : ∑ a ∈ c, pg a < m) :
    ∃ i, hit J.H J.K i := by
  classical
  by_contra! killed
  have := missing J hq
  simp [killed] at this
  exact h.not_ge this

end Integrands
