module

public import OnoSums.Basis

@[expose] public section
noncomputable section
namespace OnoSums

/-- The two entries of the projected twist of the second basis vector. -/
def projectionColumn (t b t' b' : ℂ) (e c d : A) :=
  ∃ (s : ℕ) (_ : NeZero s) (R : Pullback t b t' b' e s),
    (∑ j, twistWeights R.χ j • R.T j (0,1)) = ((c:ℂ),(d:ℂ))

theorem extract_column {t b t' b' : ℂ} {e : A} (h : Translations t b t' b' e) :
    ∃ c d, projectionColumn t b t' b' e c d := by
  obtain ⟨s,_,⟨R⟩⟩ := h
  exact ⟨⟨_,R.algebraic.1⟩,⟨_,R.algebraic.2⟩,s,‹NeZero s›,R,(R.transfer _).symm⟩

theorem column_twist {t b t' b' : ℂ} {e c d : A} (h : projectionColumn t b t' b' e c d) :
    twistMap c d (imageU t b) = (e:ℂ) • imageU t' b' := by
  obtain ⟨s,_,R,he⟩ := h
  rw [← R.transfer] at he
  have hm (v : Two) : R.R v = twistMap c d v := by
    have hv : v = v.1 • ((1,0):Two) + v.2 • ((0,1):Two) := by ext <;> simp
    conv_lhs => rw [hv,map_add,map_smul,map_smul,R.holomorphic,he]
    ext <;> simp [twistMap,mul_comm]
  exact (hm _).symm.trans R.involution

variable {U H J : Type} {I : J → Type} {D : ∀ j, PlaneData (I j)}
    {L : J → WeightLevel} {F : U ⊕ H → Frame}

/-- A quadratic twist to the given plane, or the odd self twist. -/
structure TestColumns (P : Partition D L F) (j : J) (c d : I j → A) : Prop where
  valid : ∀ i, Sum.elim (fun u => ∃ e : A, e ≠ 0 ∧
    projectionColumn (F (.inl u)).t (F (.inl u)).b ((D j).t i) ((D j).slope i) e (c i) (d i))
    (fun _ => projectionColumn ((D j).t i) ((D j).slope i)
      ((D j).t i) ((D j).slope i) (-1) (c i) (d i)) (P.label ⟨j,i⟩)

theorem columns_exist (P : Partition D L F) (j : J) : ∃ c d, TestColumns P j c d := by
  suffices h : ∀ i, ∃ c d : A, Sum.elim (fun u => ∃ e : A, e ≠ 0 ∧
      projectionColumn (F (.inl u)).t (F (.inl u)).b ((D j).t i) ((D j).slope i) e c d)
      (fun _ => projectionColumn ((D j).t i) ((D j).slope i)
        ((D j).t i) ((D j).slope i) (-1) c d) (P.label ⟨j,i⟩) by
    choose c d he using h
    exact ⟨c,d,⟨he⟩⟩
  intro i
  cases he : P.label ⟨j,i⟩ with
  | inl u =>
    obtain ⟨e,he',hr⟩ := P.twists j i u he
    obtain ⟨c,d,h⟩ := extract_column hr
    exact ⟨c,d,e,he',h⟩
  | inr k =>
    obtain ⟨f,ht,hb,_,hs⟩ := P.cm j i k he
    rw [ht,hb] at hs
    exact extract_column hs

def shiftRow (P : Partition D L F) (j : J) (c d : I j → A) (i : I j) :=
  Sum.elim (fun _ => c i / d i) (fun _ => -c i / 2) (P.label ⟨j,i⟩)

def gainRow [DecidableEq U] (P : Partition D L F) (j : J) (d : I j → A) (i : I j) : U → A :=
  Sum.elim (fun u => Pi.single u (1 / d i)) (fun _ => 0) (P.label ⟨j,i⟩)

theorem read_test [Fintype U] [DecidableEq U] {P : Partition D L F} {j : J}
    {c d : I j → A} (h : TestColumns P j c d) (ht : ∀ i, (D j).t i ≠ 0) (i : I j) :
    (D j).slope i = (shiftRow P j c d i : ℂ) +
      row (gainRow P j d i) (fun u => (F (.inl u)).b) := by
  have h := h.valid i
  unfold shiftRow gainRow
  cases he : P.label ⟨j,i⟩ with
  | inl u =>
    rw [he,Sum.elim_inl] at h
    obtain ⟨e,he',hp⟩ := h
    rw [Sum.elim_inl,Sum.elim_inl,single_row]
    exact (twist_parameters (F (.inl u)).ht (ht i) he' (column_twist hp)).2.2
  | inr k =>
    rw [he,Sum.elim_inr] at h
    have hb := (self_twist (c:=c i) (d:=d i) (ht i) (column_twist h)).2
    simpa [row] using hb

end OnoSums
