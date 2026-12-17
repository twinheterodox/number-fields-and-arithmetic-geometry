module

public import MockCoefficients.CuspCoordinates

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


open Jet Coordinates Module
variable {M r w d : ℕ} {F G : ℂ → ℂ}

/-- At each level a fixed collection of positive coefficients
generates the whole field over the field of polar parts. -/
theorem uniform_generator_rows (N r : ℕ) [NeZero N] :
    ∃ p : Fin (finrank ℂ (CuspSpace N r)) → ℕ,
      ∀ {F G : ℂ → ℂ} {d : ℕ}, Maass N r F G →
        (∀ γ ∈ Gamma1 N, restrictH F ∣[-(r:ℤ)] γ = restrictH F) → CuspData 1 d F G →
          generated algs (sequence 1 d r F G) =
            generated (polarField (-(r:ℤ)) (restrictH F)) (sequence 1 d r F G ∘ p) := by
  obtain ⟨m,B,p,hp,hB⟩ := pivot_cusp N r
  have hd : finrank ℂ (CuspSpace N r) = m := by
    simpa using Module.finrank_eq_card_basis B
  rw [hd]
  refine ⟨p,fun {F G d} hm hi c => ?_⟩
  let E := polarField (-(r:ℤ)) (restrictH F)
  let a := sequence 1 d r F G
  obtain ⟨b,g,_,_,_,hr⟩ := split_at_poles hm hi c
  have hx : MockCoefficients.expansion E a (fun n => rows 1 b (n+1)) (MockCoefficients.weight r)
      (fun n i => cuspRows N r (B i) n) (fun i => B.repr g i) := by
    refine ⟨fun n => (hr n).1,fun n => ?_,fun n => ?_,
      fun n i => le_polar _ _ (hB i n),fun n => ?_⟩
    · unfold MockCoefficients.weight
      exact pow_mem (add_mem (natCast_mem _ n) (one_mem _)) _
    · exact pow_ne_zero _ (by exact_mod_cast Nat.succ_ne_zero n)
    · unfold a MockCoefficients.weight
      rw [(hr n).2,cusp_basis_rows B g n]
      exact congrArg (_ + ·) (Finset.sum_congr rfl (fun i _ => mul_comm _ _))
  have hl : E ≤ generated algs a :=
    field_le_coefficients (w := 1) hm (by simpa using c)
  have hf := coefficient_field (le_polar _ _) hl
    (finite_inverse _ _ hx.2.2.2.1 (cusp_rows_independent B.linearIndependent)) hx
  apply le_antisymm
  · change generated algs a ≤ generated E (a ∘ p)
    rw [hf]
    apply generated_mono le_sup_left
    intro i
    have hc : B.repr g i = MockCoefficients.weight r (p i) * a (p i) - rows 1 b (p i+1) := by
      rw [hp,← cusp_row]
      exact eq_sub_of_add_eq' (hr (p i)).2.symm
    rw [hc]
    have hsub : E ≤ generated E (a ∘ p) := le_sup_left
    exact sub_mem (mul_mem (hsub (hx.2.1 _)) (member_generated E (a ∘ p) i))
      (hsub (hr _).1)
  · exact generated_mono hl (fun i => member_generated algs a (p i))

/-- Recover the field in the original period, even when normalization
inserts zero rows. The row set depends only on level, weight and width. -/
theorem original_generator_rows (M r w : ℕ) (hM : 0 < M) (hw : 0 < w) :
    ∃ p : Fin (finrank ℂ (CuspSpace ((w*M)^2) r)) → ℕ,
      ∀ {F G : ℂ → ℂ} {d : ℕ}, Maass M r F G → CuspData w d F G →
        generated algs (sequence w d r F G) =
          generated (polarField (-(r:ℤ)) (restrictH F)) (sequence w d r F G ∘ p) := by
  have ht := mul_pos hw hM
  let : NeZero ((w*M)^2) := ⟨(pow_pos ht _).ne'⟩
  obtain ⟨p,hp⟩ := uniform_generator_rows ((w*M)^2) r
  let q := fun i => (p i + 1)/M - 1
  refine ⟨q,fun {F G d} h c => ?_⟩
  have hh := raise_level h hw
  obtain ⟨e,he⟩ := unit_data hh
  have hf := hp (dilate_maass hh) (dilate_invariant hh) (d := e) (by simpa using he)
  rw [sparse_field hh c he,field_dilate ht] at hf
  let E := polarField (-(r:ℤ)) (restrictH F)
  apply le_antisymm
  · rw [hf]
    apply generated_mono le_sup_left
    intro i
    rw [Function.comp_apply,sequence,sparse_coefficient hh c he (Nat.succ_pos _)]
    split
    · rename_i hi
      have hx := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hi) hM
      have hv := member_generated E (sequence w d r F G ∘ q) i
      simp only [Function.comp_apply,sequence,q,Nat.sub_add_cancel hx] at hv
      exact hv
    · exact zero_mem _
  · exact generated_mono (field_le_coefficients h c)
      (fun i => member_generated algs (sequence w d r F G) (q i))

end Arithmetic
end MockCoefficients
