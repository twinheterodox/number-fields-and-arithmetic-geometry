module

public import Adelic.PrimeCount
public import Adelic.Inertia
public import Mathlib.Data.Nat.Squarefree

@[expose] public section
noncomputable section
namespace Adelic.Sieve
open Finset Filter

variable {S N ℓ n : ℕ}

/-- Apart from a uniformly small set there is a prime over the branch at
one, even after omitting an arbitrary coefficient prime. -/
theorem available (hS : 0 < S) (hl : ℓ.Prime) (hn : 0 < n) (hb : n ≤ 2*N)
    (he : n ∉ few S N) : ∃ p : ℕ, p.Prime ∧ p ≠ ℓ ∧ ¬p ∣ S ∧ p ∣ n := by
  by_contra h
  apply he
  by_cases hs : Short (bits N) n
  · obtain ⟨a,d,ha,hd,hdn,hf⟩ := Nat.sq_mul_squarefree_of_pos hn
    have hdl := hs d (by rw [← hdn]; exact dvd_mul_right _ _)
    let t := a.primeFactors.erase ℓ
    have ht : t ⊆ S.primeFactors := by
      intro p hp
      obtain ⟨hnl,hp'⟩ := mem_erase.mp hp
      obtain ⟨hpp,hpa,_⟩ := Nat.mem_primeFactors.mp hp'
      exact Nat.mem_primeFactors.mpr ⟨hpp,by
        by_contra hps
        exact h ⟨p,hpp,hnl,hps,hdn ▸ dvd_mul_of_dvd_right hpa _⟩,hS.ne'⟩
    let r := ∏ p ∈ t, p
    have hr : r ≤ S := Nat.le_of_dvd hS
      ((prod_dvd_prod_of_subset _ _ (fun p => p) ht).trans (Nat.prod_primeFactors_dvd _))
    obtain ⟨u,hu,heq⟩ : ∃ u : ℕ, (u = 1 ∨ u.Prime) ∧ r*u = a := by
      by_cases hℓ : ℓ ∈ a.primeFactors
      · exact ⟨ℓ,Or.inr hl,(prod_erase_mul _ (fun p => p) hℓ).trans
          (Nat.prod_primeFactors_of_squarefree hf)⟩
      · exact ⟨1,Or.inl rfl,by
          simp [r,t,erase_eq_of_notMem hℓ,Nat.prod_primeFactors_of_squarefree hf]⟩
    have hm : u ∈ primesOrOne (2*N/d^2) := by
      rcases hu with rfl|hu
      · exact mem_insert_self _ _
      refine mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),hu⟩)
      apply (Nat.le_div_iff_mul_le (Nat.pow_pos hd)).mpr
      rw [mul_comm]
      have hle : u ≤ a := Nat.le_of_dvd ha (heq ▸ dvd_mul_left u r)
      exact (Nat.mul_le_mul_left _ hle).trans (hdn.le.trans hb)
    apply mem_union_right
    refine mem_biUnion.mpr ⟨d-1,mem_range.mpr (by omega),?_⟩
    rw [Nat.sub_add_cancel hd]
    exact mem_image.mpr ⟨(r,u),mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hr),hm⟩,
      by change d^2*(r*u) = n; rw [heq,hdn]⟩
  · exact mem_union_left _ (in_tail hn hb hs)

theorem scarce (S : ℕ) : Negligible (fun N x => size x .one ∈ few S N) where
  ints := ((few_count S).image Nat.succ).mono (by
    filter_upwards with N
    rintro n ⟨hn,_,he⟩
    rw [size_nat_one hn.le] at he
    exact ⟨n-1,he,Nat.sub_add_cancel hn.le⟩)
  rats := (value_count (V := few S) (few_count S)).mono
    (Eventually.of_forall fun _ _ ⟨_,hh,he⟩ => ⟨hh,.one,he⟩)

variable {Γ F : Type} [Group Γ] [Group F] [Finite F] {v : Place} {C : ℕ}

theorem regular {I : ℕ → Subgroup Γ} {t : Loops F v C} {x : ℚ} {f : Γ →* F}
    (hS : 0 < S) (hc : Contact I t S x f) (hx : Valid x) (hb : ht x ≤ N)
    (he : size x .one ∉ few S N) (hl : bits (2*N) < v.p) :
    ∃ e : F ≃* F, e (t.u .one) ∈ f.range := by
  let n := size x .one
  have hn := hx .one
  have hm : n ≤ 2*N := (size_le x .one).trans (Nat.mul_le_mul_left _ hb)
  obtain ⟨p,hp,hpl,hps,hpn⟩ := available hS v.prime hn hm he
  have hv := hp.factorization_pos_of_dvd hn.ne' hpn
  have hu : n.factorization p ≤ bits (2*N) := Nat.factorization_le_of_le_pow
    ((hm.trans (below_bits _).le).trans (Nat.pow_le_pow_left hp.two_le _))
  have hcop : (orderOf (t.u .one)).Coprime (n.factorization p) :=
    t.regular.symm ▸ Nat.coprime_of_lt_prime hv.ne' (hu.trans_lt hl) v.prime
  obtain ⟨e,hh⟩ := (hc p hp hpl hps).2 .one hpn
  rw [cyclic_power _ hcop] at hh
  refine ⟨e,?_⟩
  have hr : e (t.u .one) ∈ (I p).map f := by
    rw [hh]
    exact Subgroup.mem_map_of_mem _ (Subgroup.mem_zpowers _)
  obtain ⟨g,_,hg⟩ := Subgroup.mem_map.mp hr
  exact ⟨g,hg⟩

end Adelic.Sieve
