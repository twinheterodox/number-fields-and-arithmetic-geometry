module

public import MockCoefficients.Rates

@[expose] public section
noncomputable section
namespace MockCoefficients
open Function


namespace Arcs.Charts
open Set Filter
open scoped Topology Classical
variable {J : Type} (D : Charts J) {b : ℝ}

def tops (b : ℝ) := {x : ℝ | ∃ j, D.rate j = b ∧ D.center j = x}

theorem bounded_tops (hb : 0 < b) (a : ℝ) :
    (D.tops b ∩ Icc (a-2) (a+2)).Finite := by
  obtain ⟨B,hB⟩ := D.c_bound hb
  refine ((finite_int B).image2 (fun c d : ℤ => -(d:ℝ) / c)
    (finite_int ((|a|+2)*B))).subset ?_
  rintro _ ⟨⟨j,hj,rfl⟩,h₁,h₂⟩
  have h : |D.center j| ≤ |a|+2 := by
    have ht := abs_le.mp (le_refl |a| : |a| ≤ |a|)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have he : |D.center j| * |(D.c j:ℝ)| = |(D.d j:ℝ)| := by
    rw [← abs_mul,center,div_mul_cancel₀ _ (D.c_ne j),abs_neg]
  have hc := hB j hj.ge
  exact ⟨_,hc,D.d j,he.ge.trans (mul_le_mul h hc (abs_nonneg _) (by positivity)),rfl⟩

theorem common_period {m : ℕ} (f : Fin m → J) :
    ∃ q : ℕ, 0 < q ∧ ∀ i, ∃ t : ℤ, (q:ℝ) * D.center (f i) = t := by
  let q := ∏ i, (D.c (f i)).natAbs
  refine ⟨q,Finset.prod_pos fun i _ => Int.natAbs_pos.mpr (D.nc _),fun i => ?_⟩
  have h : D.c (f i) ∣ (q:ℤ) :=
    Int.dvd_natCast.mpr (Finset.dvd_prod_of_mem (fun j => (D.c (f j)).natAbs) (Finset.mem_univ i))
  obtain ⟨r,hr⟩ := h
  refine ⟨-D.d (f i) * r,?_⟩
  have he : (q:ℝ) = (D.c (f i):ℝ) * r := by exact_mod_cast hr
  rw [he,center,Int.cast_mul,Int.cast_neg]
  have hn := D.c_ne (f i)
  field_simp

theorem choose_interval (hb : 0 < b) (he : b ∈ range D.rate) :
    ∃ l : ℝ, ∃ S : Set ℝ, S.Finite ∧ S.Nonempty ∧ S ⊆ D.tops b ∩ Ioo l (l+1) ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x ∈ Icc l (l+1), ∀ y ∈ D.tops b, |x-y| ≤ s^2 → y ∈ S := by
  obtain ⟨j,hj⟩ := he
  let a := D.center j
  let T := D.tops b ∩ Icc (a-2) (a+2)
  have ht : T.Finite := D.bounded_tops hb a
  obtain ⟨l,⟨hl,hr⟩,hm⟩ := (Ioo_infinite (show a-1 < a by linarith)).exists_notMem_finite
    (ht.union (ht.image (fun x => x-1)))
  have h₁ : l ∉ T := fun h => hm (Or.inl h)
  have h₂ : l+1 ∉ T := fun h => hm (Or.inr ⟨_,h,by ring⟩)
  refine ⟨l,T ∩ Ioo l (l+1),ht.inter_of_left _,⟨a,⟨⟨j,hj,rfl⟩,by constructor <;> linarith⟩,
    hr,by linarith⟩,fun _ h => ⟨h.1.1,h.2⟩,?_⟩
  have hz : Tendsto (fun s : ℝ => s^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).pow 2
  have hu : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ y ∈ T, s^2 < |l-y| ∧ s^2 < |l+1-y| := by
    refine (eventually_all_finite ht).mpr fun y hy => ?_
    have e₁ : l ≠ y := fun e => h₁ (e.symm ▸ hy)
    have e₂ : l+1 ≠ y := fun e => h₂ (e.symm ▸ hy)
    exact (hz.eventually (gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr e₁)))).and
      (hz.eventually (gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr e₂))))
  filter_upwards [hu,hz.eventually (gt_mem_nhds zero_lt_one)] with s hs hs'
  rintro x ⟨hx,hx'⟩ y hy hxy
  obtain ⟨h₃,h₄⟩ := abs_le.mp hxy
  have hT : y ∈ T := ⟨hy,by constructor <;> linarith⟩
  obtain ⟨h₅,h₆⟩ := hs y hT
  exact ⟨hT,by cases lt_abs.mp h₅ <;> linarith,by cases lt_abs.mp h₆ <;> linarith⟩

end Arcs.Charts


namespace Arcs.Charts
open Set Filter
open scoped Topology Classical
variable {J : Type} (D : Charts J) {b : ℝ}

theorem select (hb : 0 < b) (he : b ∈ range D.rate) :
    ∃ (l : ℝ) (m : ℕ) (f : Fin m → J), Nonempty (Fin m) ∧ Injective (D.center ∘ f) ∧
      (∀ i, D.center (f i) ∈ Ioo l (l+1)) ∧ (∀ i, D.rate (f i) = b) ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x ∈ remainder l (D.center ∘ f) s,
        ∀ j, D.rate j = b → s^2 < |x-D.center j| := by
  obtain ⟨l,S,hs,hne,hsub,hu⟩ := D.choose_interval hb he
  let _ := hs.fintype
  let e := (Fintype.equivFin S).symm
  have h (i) := (hsub (e i).property).1
  change ∀ i, ∃ j, D.rate j = b ∧ D.center j = (e i).val at h
  choose f hf he' using h
  obtain ⟨a,ha⟩ := hne
  refine ⟨l,_,f,⟨e.symm ⟨a,ha⟩⟩,?_,?_,hf,?_⟩
  · intro i j hij
    exact e.injective (Subtype.ext ((he' i).symm.trans (hij.trans (he' j))))
  · intro i
    rw [he']
    exact (hsub (e i).property).2
  filter_upwards [hu] with s hs'
  rintro x ⟨hx,hx'⟩ j hj
  by_contra! hn
  have hm := hs' x hx _ ⟨j,hj,rfl⟩ hn
  obtain ⟨i,hi⟩ := e.surjective ⟨D.center j,hm⟩
  apply hx'
  refine mem_iUnion.mpr ⟨i,?_⟩
  rw [comp_apply,he',hi]
  exact hn

end Arcs.Charts

end MockCoefficients
