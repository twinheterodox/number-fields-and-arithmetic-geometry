module

public import PeriodDimension.Critical

@[expose] public section
noncomputable section
namespace PeriodDimension
open Real IntermediateField Submodule Set

variable {x : Plane} {P : ℕ → Set ℂ} {D W : Words}

theorem twisted_obstruction {e : ℕ} (he : 0 < e) (ht : twistData x P e)
    (i : Fin 2) (hx : x i ≠ 0) (z : ℂ) (a : A) (ha : a ≠ 0)
    (hz : (π:ℂ)^e * z = (a:ℂ) * x i) (d : ℕ) : z ∉ span A (P d) := by
  intro hm
  let v := fun t : P d => t.val
  have h : z ∈ span A (range v) := by simpa [v] using hm
  obtain ⟨b,hb⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  obtain ⟨G,inst,m,ρ,σ,χ,L,X,Y,u,hi,hu,hu0,hj,hs,ho⟩ := ht d b.support
  let r : Plane →ₗ[ℂ] ℂ := ((a:ℂ) / (π:ℂ)^e) • LinearMap.proj i
  let l := ∑ t ∈ b.support, (b t : ℂ) • L t
  have hp : (π:ℂ)^e ≠ 0 := pow_ne_zero e (Complex.ofReal_ne_zero.mpr pi_ne_zero)
  have hr : r x ≠ 0 := mul_ne_zero (div_ne_zero (by exact_mod_cast ha) hp) hx
  have eq (g : G) : r (ρ g x) = l (σ g) := by
    obtain ⟨R,hR,hπ,hl,hx'⟩ := ho g
    have hpair : (z,l (σ g)) ∈ R := by
      have hsum : ∑ t ∈ b.support, b t • (t.val,L t (σ g)) ∈ R :=
        R.sum_mem fun t ht => R.smul_mem (hl t ht) _
      rw [← hb]
      convert hsum using 1
      apply Prod.ext
      · rw [Prod.fst_sum]; rfl
      · rw [Prod.snd_sum]; simp only [l,LinearMap.sum_apply]; rfl
    have hlhs : ((a:ℂ) * x i,(a:ℂ) * ((χ g)^e * ρ g x i)) ∈ R :=
      R.smul_mem (hx' i) a
    have hrhs : ((π:ℂ)^e * z,(χ g * (π:ℂ))^e * l (σ g)) ∈ R :=
      R.mul_mem (R.pow_mem hπ e) hpair
    rw [hz] at hrhs
    have ht' := pair_eq hR hlhs hrhs
    rw [mul_pow,mul_left_comm (a:ℂ),mul_assoc] at ht'
    have hn : χ g ≠ 0 := (Group.isUnit g |>.map χ).ne_zero
    have hc := mul_left_cancel₀ (pow_ne_zero e hn) ht'
    change (a:ℂ) / (π:ℂ)^e * ρ g x i = _
    rw [div_mul_eq_mul_div,div_eq_iff hp,hc,mul_comm]
  obtain ⟨k,_,hk⟩ := linear ρ σ hi r x hr l eq _ Y hj d hs.bound (-(e:ℂ)) u hu
    (by simp [hu0])
  have hk' : (e:ℂ) + k = 0 := by rw [← hk,add_neg_cancel]
  have : e+k = 0 := by exact_mod_cast hk'
  omega

theorem critical_exclusion (hb : brown x) (hl : levelOne x P D) (hc : cylinders)
    (R : Resolution P) (s : Index) (hs : s.val < 10)
    (ht : twistData x P (10-s.val)) : ¬ effective (critical s) := by
  rintro ⟨d,hd⟩
  obtain ⟨c,hn,he⟩ := hb.scaled s
  have hi := hl.column hc R (show chen D D from fun _ _ h => Or.inl h)
  exact twisted_obstruction (by omega) ht _ (hi.ne_zero _) _ c hn he d (volume_span hc R _ hd)

theorem critical_lower (hb : brown x) (hl : levelOne x P D) (hc : cylinders)
    (R : Resolution P) (s : Index) (d : ℕ) (hd : d < 11) : critical s ∉ volumes d := by
  intro hm
  have hi := hl.column hc R (show chen D D from fun _ _ h => Or.inl h)
  let K := adjoin A (volumes 10 ∪ curves D)
  have hp : (π:ℂ) ∈ K := subset_adjoin A _ (Or.inl (volumes_mono (by decide : 1 ≤ 10)
    (by simpa using compact_le 1 (pi_compact 1))))
  obtain ⟨c,hn,he⟩ := hb.factor K hp s
  have hm' : critical s ∈ K := subset_adjoin A _ (Or.inl (volumes_mono (by omega : d ≤ 10) hm))
  have hmem : x (side s) ∈ K := by
    have hh := K.mul_mem (K.inv_mem c.property) hm'
    rwa [he,inv_mul_cancel_left₀ (by exact_mod_cast hn : (c:ℂ) ≠ 0)] at hh
  exact hi.transcendental _ (isAlgebraic_algebraMap (⟨_,hmem⟩ : K))

end PeriodDimension
