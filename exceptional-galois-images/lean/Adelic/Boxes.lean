module

public import Adelic.Residues

@[expose] public section
noncomputable section
namespace Adelic
open Finset Filter

/-- Common exceptional predicates for the integer interval and the height box. -/
structure Negligible (E : ℕ → ℚ → Prop) : Prop where
  ints : Rare 1 (fun N => {n : ℕ | 1 < n ∧ n ≤ N ∧ E N n})
  rats : Rare 2 (fun N => {x : ℚ | Valid x ∧ ht x ≤ N ∧ E N x})

variable {E D : ℕ → ℚ → Prop}

theorem Negligible.sub (h : Negligible E)
    (he : ∀ᶠ N in atTop, ∀ x, Valid x → ht x ≤ N → D N x → E N x) :
    Negligible D where
  ints := h.ints.mono (he.mono fun _ hn _ ⟨ha,hb,hc⟩ =>
    ⟨ha,hb,hn _ (valid_nat ha) ((ht_nat ha.le).le.trans hb) hc⟩)
  rats := h.rats.mono (he.mono fun _ hn x ⟨ha,hb,hc⟩ => ⟨ha,hb,hn x ha hb hc⟩)

theorem Negligible.or (h : Negligible E) (g : Negligible D) :
    Negligible (fun N x => E N x ∨ D N x) where
  ints := (h.ints.union g.ints).mono (Eventually.of_forall fun _ _ ⟨ha,hb,hc⟩ =>
    hc.imp (fun he => ⟨ha,hb,he⟩) (fun he => ⟨ha,hb,he⟩))
  rats := (h.rats.union g.rats).mono (Eventually.of_forall fun _ _ ⟨ha,hb,hc⟩ =>
    hc.imp (fun he => ⟨ha,hb,he⟩) (fun he => ⟨ha,hb,he⟩))

namespace Sieve

def RowBound (N : ℕ) (E : ℚ → Prop) : Prop :=
  ∀ (s : Bool) (b : ℕ), 0 < b → b ≤ N → ∃ A : Finset ℕ, A.card * bits N ≤ N+1 ∧
    ∀ x : ℚ, x.den = b → withSign s x.num.natAbs = x.num → x.num.natAbs ≤ N →
    Valid x → E x → x.num.natAbs ∈ A

theorem boxes (h : ∀ᶠ N in atTop, RowBound N (E N)) : Negligible E := by
  classical
  constructor
  · refine ⟨2,?_⟩
    filter_upwards [h,eventually_gt_atTop 0] with N hN hn
    obtain ⟨A,ha,hb⟩ := hN true 1 (by decide) hn
    refine ⟨A,?_,by rw [pow_one]; omega⟩
    rintro n ⟨hp,hl,he⟩
    simpa using hb n (Rat.den_natCast _) (by simp [withSign]) (by simpa) (valid_nat hp) he
  · refine ⟨4,?_⟩
    filter_upwards [h,eventually_gt_atTop 0] with N hN hn
    let I := Bool × Fin N
    have hr (i : I) := hN i.1 (i.2.val+1) (by omega) i.2.isLt
    choose A ha hb using hr
    let V (i : I) := (A i).image (fun m => (withSign i.1 m : ℚ) / (i.2.val+1 : ℕ))
    refine ⟨univ.biUnion V,?_,?_⟩
    · rintro x ⟨hv,hx,he⟩
      obtain ⟨s,hs⟩ := sign_exists x.num
      obtain ⟨hu,hd⟩ := max_le_iff.mp hx
      have hp := x.den_pos
      let i : I := (s,⟨x.den-1,by omega⟩)
      have hi : i.2.val+1 = x.den := Nat.sub_add_cancel hp
      refine mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr
        ⟨_,hb i x hi.symm hs hu hv he,?_⟩⟩
      rw [hi,show withSign i.1 x.num.natAbs = x.num from hs,Rat.num_div_den]
    calc
      _ ≤ (∑ i, (V i).card) * bits N := Nat.mul_le_mul_right _ card_biUnion_le
      _ ≤ ∑ _i : I, (N+1) := by
        rw [sum_mul]
        exact sum_le_sum fun i _ => (Nat.mul_le_mul_right _ card_image_le).trans (ha i)
      _ = 2*N*(N+1) := by simp [I]
      _ ≤ 2*N*(2*N) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring

/-- A weak consequence of the prime count for the fixed splitting field. -/
def Many (G : ℕ → Prop) : Prop :=
  ∀ᶠ Y in atTop, ∃ P : Finset ℕ, Y ≤ P.card^2 ∧
    ∀ q ∈ P, q.Prime ∧ G q ∧ Y ≤ q ∧ q ≤ 2*Y

def width (K B H N : ℕ) := (2*K^2*(B*bits N)+bits N+H)^2

theorem slow_width {K B H : ℕ → ℕ} (hk : Slow K) (hb : Slow B) (hh : Slow H) :
    Slow fun N => width (K N) (B N) (H N) N :=
  (((((Slow.const 2).mul (hk.pow 2)).mul (hb.mul Slow.length)).add Slow.length).add hh).pow 2

def GoodTest (G : ℕ → Prop) (K H Q : ℕ) (W : ℚ → Prop) : Prop :=
  ∀ q : ℕ, q.Prime → G q → H ≤ q → q ≤ Q →
    ∃ R : Finset (ZMod q), q ≤ K*R.card ∧ ∀ x, Valid x → Hit R x → W x

theorem family {G : ℕ → Prop} {K B H N : ℕ} {ι : Type} [Fintype ι]
    (W : ι → ℚ → Prop) (hc : Fintype.card ι ≤ B)
    (hw : ∀ i, GoodTest G K H (2*width K B H N) (W i))
    (P : Finset ℕ) (hm : width K B H N ≤ P.card^2)
    (hp : ∀ q ∈ P, q.Prime ∧ G q ∧ width K B H N ≤ q ∧ q ≤ 2*width K B H N)
    (hl : 2*K^2*(B*bits N)*(2*width K B H N)^2 ≤ N) :
    RowBound N (fun x => ∃ i, ¬ W i x) := by
  classical
  intro s b hb hn
  have hsize : 2*K^2*(B*bits N)+bits N ≤ P.card := by
    unfold width at hm
    exact (Nat.le_add_right _ H).trans (le_of_not_gt fun h =>
      (not_lt_of_ge hm) (Nat.pow_lt_pow_left h (by decide)))
  have ht (i : ι) (q : ℕ) (hq : q ∈ P) :=
    hw i q (hp q hq).1 (hp q hq).2.1
      (((Nat.le_add_left H _).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans
        (hp q hq).2.2.1) (hp q hq).2.2.2
  choose R hr hs using ht
  have hr' (i : ι) := row s hb hn P (fun q h => ⟨(hp q h).1,(hp q h).2.2.2⟩)
    (R i) (hr i) hsize hl
  choose A ha he using hr'
  refine ⟨univ.biUnion A,?_,?_⟩
  · by_cases hB : B = 0
    · have hz : (univ : Finset ι) = ∅ := card_eq_zero.mp (by rw [card_univ]; omega)
      simp [hz]
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hB)
    calc
      _ = (univ.biUnion A).card * (B*bits N) := by ring
      _ ≤ (∑ i, (A i).card) * (B*bits N) := Nat.mul_le_mul_right _ card_biUnion_le
      _ ≤ ∑ _i : ι, (N+1) := by rw [sum_mul]; exact sum_le_sum fun i _ => ha i
      _ ≤ _ := by simpa only [sum_const,card_univ,smul_eq_mul] using Nat.mul_le_mul_right (N+1) hc
  · rintro x hx ha' hu hv ⟨i,hi⟩
    exact mem_biUnion.mpr ⟨i,mem_univ _,he i x hx ha' hu fun q h hit => hi (hs i q h x hv hit)⟩

theorem sieve {G : ℕ → Prop} {K B H : ℕ → ℕ} {ι : ℕ → Type} [∀ n, Fintype (ι n)]
    (hg : Many G) (hk : Slow K) (hb : Slow B) (hh : Slow H)
    (W : ∀ n, ι n → ℚ → Prop) (hc : ∀ n, Fintype.card (ι n) ≤ B n)
    (hw : ∀ n i, GoodTest G (K n) (H n) (2*width (K n) (B n) (H n) n) (W n i)) :
    Negligible (fun n x => ∃ i, ¬ W n i x) := by
  have hw' := slow_width hk hb hh
  have hl := (((Slow.const 2).mul (hk.pow 2)).mul (hb.mul Slow.length)).mul
    (((Slow.const 2).mul hw').pow 2)
  have ht : Tendsto (fun n => width (K n) (B n) (H n) n) atTop atTop := by
    apply tendsto_atTop_mono _ bits_atTop
    intro n
    unfold width
    exact ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_self_pow (by decide) _)
  apply boxes
  filter_upwards [ht.eventually hg,hl.small] with n hn ha
  obtain ⟨P,hm,hp⟩ := hn
  exact family (W n) (hc n) (hw n) P hm hp ha

end Sieve
end Adelic
