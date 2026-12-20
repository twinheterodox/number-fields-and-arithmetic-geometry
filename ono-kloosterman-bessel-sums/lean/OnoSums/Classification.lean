module

public import OnoSums.Pullback

@[expose] public section
noncomputable section
namespace OnoSums

def Translations (t b t' b' : ℂ) (e : A) :=
  ∃ (s : ℕ) (_ : NeZero s), Nonempty (Pullback t b t' b' e s)

theorem translation_map {t b t' b' : ℂ} {e : A} (h : Translations t b t' b' e) :
    ∃ c d : A, twistMap c d (imageU t b) = (e:ℂ) • imageU t' b' := by
  obtain ⟨s,_,⟨d⟩⟩ := h
  exact d.map_exists

variable {U H J : Type} {I : J → Type} {D : ∀ j, PlaneData (I j)}
    {L : J → WeightLevel} {F : U ⊕ H → Frame}

structure Partition (D : ∀ j, PlaneData (I j)) (L : J → WeightLevel)
    (F : U ⊕ H → Frame) where
  label : (Σ j, I j) → U ⊕ H
  covers : Function.Surjective label
  occurs : ∀ k, ∃ j i, (D j).t i = (F k).t
  Ω : H → ℂ
  periods : ∀ h, Ω h ≠ 0
  twists : ∀ j i u, label ⟨j,i⟩ = Sum.inl u →
    ∃ e : A, e ≠ 0 ∧ Translations (F (.inl u)).t (F (.inl u)).b ((D j).t i) ((D j).slope i) e
  cm : ∀ j i h, label ⟨j,i⟩ = Sum.inr h →
    ∃ f : Frame, f.t = (D j).t i ∧ f.b = (D j).slope i ∧
      f.CMData (Ω h) ((L j).k-1) ∧ Translations f.t f.b f.t f.b (-1)

namespace Partition
variable (P : Partition D L F)

def bases : U ⊕ H → ℂ := Sum.elim (fun u => (F (.inl u)).t) (fun h => cmBase (P.Ω h))

theorem nz : ∀ k, P.bases k ≠ 0 := by
  rintro (u|h)
  · exact (F (.inl u)).ht
  · exact div_ne_zero tate_ne (pow_ne_zero _ (P.periods h))

variable [∀ j, Fintype (I j)] {a : Fourier} (hc : ∀ j, (D j).Comparison a (L j))
include hc

theorem factors (i : Σ j, I j) : ∃ m c g : A, m ≠ 0 ∧
    (∀ u, P.label i = Sum.inl u → g ≠ 0) ∧
    (D i.1).t i.2 = (m:ℂ) * P.bases (P.label i) ^
      Sum.elim (fun _ => 1) (fun _ => (L i.1).k-1) (P.label i) ∧
    (D i.1).slope i.2 = (c:ℂ) + (g:ℂ) *
      Sum.elim (fun u => (F (.inl u)).b) (fun _ => 0) (P.label i) := by
  obtain ⟨j,i⟩ := i
  cases he : P.label ⟨j,i⟩ with
  | inl u =>
    obtain ⟨e,he',hr⟩ := P.twists j i u he
    obtain ⟨c,d,h⟩ := translation_map hr
    obtain ⟨hd,ht,hb⟩ := twist_parameters (F (.inl u)).ht ((hc j).scale i) he' h
    exact ⟨e/d,c/d,1/d,div_ne_zero he' hd,fun _ _ => one_div_ne_zero hd,
      by rw [Sum.elim_inl,pow_one]; exact ht,hb⟩
  | inr k =>
    obtain ⟨f,ht,hb,hcm,hs⟩ := P.cm j i k he
    obtain ⟨c,d,h⟩ := translation_map hs
    obtain ⟨m,hm,hf⟩ := Frame.cm_scale hcm
    have hb' := (self_twist (c:=c) (d:=d) f.ht h).2
    exact ⟨m,-c/2,0,hm,by simp,ht.symm.trans hf,by simpa using hb.symm.trans hb'⟩

include P in
theorem classify : ∃ C : Classes (Σ j, I j) U H,
    C.label = P.label ∧ C.x = P.bases ∧ Representatives F D C ∧ Shares D L C := by
  choose m c g hm hg ht hb using P.factors hc
  let C : Classes (Σ j, I j) U H :=
    ⟨P.label,P.covers,P.bases,P.nz,fun u => (F (.inl u)).b,m,hm,c,g,hg⟩
  exact ⟨C,rfl,rfl,⟨fun _ => rfl,P.occurs⟩,⟨fun j i => ht ⟨j,i⟩,fun j i => hb ⟨j,i⟩⟩⟩

end Partition
end OnoSums
