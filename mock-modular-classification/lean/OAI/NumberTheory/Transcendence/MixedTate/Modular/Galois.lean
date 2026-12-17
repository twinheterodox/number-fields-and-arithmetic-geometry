-- Adapted from openai/math (Apache-2.0) for Lean 4.36.0. See PROVENANCE.md.
module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Exclusion
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveGalois
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.BoundedDen
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.SL
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

/-!
# Galois, Fricke and newforms

Using the Galois action on q-expansions at cusps,
we deduce the theory of Galois conjugation of newforms used here.
Trace kernels behave well under Galois. We additionally track Fricke.
Combining with multiplicity one gives the Fricke and complex conjugation compatibilities.

This completes `Weight.Theory` and the related inputs in weight 2.
-/

@[expose] public section
noncomputable section

open CongruenceSubgroup ModularForm UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular
open Elliptic

namespace Weight

local instance : QGalois := MCurve.assemblyStepQGalois

variable {m N : ℕ}

namespace Descent

/-! ### Cyclotomic -/

def Cyclo (σ : Gal(ℂ/ℚ)) (u : (ZMod N)ˣ) : Prop :=
  ∀ z : ℂ, z ^ N = 1 → σ z = z ^ (u : ZMod N).val

theorem exists_cyclo (σ : Gal(ℂ/ℚ)) (N : ℕ) [NeZero N] :
    ∃ u : (ZMod N)ˣ, Cyclo σ u := by
  have h := (Complex.isPrimitiveRoot_exp N (NeZero.ne _)).card_rootsOfUnity
  exact ⟨modularCyclotomicCharacter ℂ h σ, fun z hz =>
    modularCyclotomicCharacter.spec ℂ h σ (rootsOfUnity.mkOfPowEq z hz).property⟩

variable {σ : Gal(ℂ/ℚ)} {u : (ZMod N)ˣ}

theorem Cyclo.eq_cast [NeZero N] (hu : Cyclo σ u) {a : ℕ} (ha : ∀ z : ℂ, z ^ N = 1 → σ z = z ^ a) :
    (u : ZMod N) = a := by
  have h := (Complex.isPrimitiveRoot_exp N (NeZero.ne _)).card_rootsOfUnity
  refine (modularCyclotomicCharacter.unique ℂ h σ ?_).trans
    (modularCyclotomicCharacter.unique ℂ h σ ?_).symm
  · exact fun t ht => hu t (mem_rootsOfUnity' _ _ |>.mp ht)
  · intro t ht
    have ht' := (mem_rootsOfUnity' _ _).mp ht
    rw [ZMod.val_natCast]
    exact (ha t ht').trans (pow_eq_pow_mod a ht')

/-! ### Matrix conjugation -/

open Matrix

structure Twists (u : (ZMod N)ˣ) (γ δ : SL(2, ℤ)) : Prop where
  a : (δ 0 0 : ZMod N) = γ 0 0
  b : (δ 0 1 : ZMod N) = (γ 0 1) * (u : ZMod N)
  c : (δ 1 0 : ZMod N) = (γ 1 0) * (↑u⁻¹ : ZMod N)
  d : (δ 1 1 : ZMod N) = γ 1 1

variable {γ δ : SL(2, ℤ)}

theorem Twists.one (u : (ZMod N)ˣ) : Twists u 1 1 := by constructor <;> simp

theorem Twists.flip (h : Twists u γ δ) : Twists u⁻¹ δ γ :=
  ⟨h.a.symm, by rw [h.b]; simp, by rw [h.c]; simp, h.d.symm⟩

theorem twists (u : (ZMod N)ˣ) (γ : SL(2, ℤ)) :
    ∃ δ, Twists u γ δ := by
  let r := red N γ
  let s : SL(2, ZMod N) :=
    ⟨!![r 0 0, r 0 1 * ↑u; r 1 0 * ↑u⁻¹, r 1 1], by
      rw [det_fin_two_of, mul_mul_mul_comm (r 0 1)]
      simpa only [Units.mul_inv, mul_one, det_fin_two] using r.property⟩
  obtain ⟨δ, he⟩ := SL2_surjective_mod N s
  have e (i j : Fin 2) : (δ i j : ZMod N) = s i j :=
    congrArg (fun t : SL(2, ZMod N) => t i j) he
  exact ⟨δ, e 0 0, e 0 1, e 1 0, e 1 1⟩

theorem Twists.spec (h : Twists u γ δ) :
    let D := diagonal ![1, (u : ZMod N)]
    (red N γ).1 * D = D * (red N δ).1 := by
  ext i j
  rw [mul_diagonal, diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [h.a, h.b, h.c, h.d]
  · rw [mul_left_comm]; simp
  · exact mul_comm ..

theorem Twists.gamma0 (h : Twists u γ δ) (hγ : γ ∈ Gamma0 N) : δ ∈ Gamma0 N :=
  Gamma0_mem.mpr (by rw [h.c, Gamma0_mem.mp hγ, zero_mul])

variable {K : ℕ}

theorem Twists.gamma1 (h : Twists u γ δ) (hK : K ∣ N) (hγ : γ ∈ Gamma1 K) :
    δ ∈ Gamma1 K := by
  rw [Gamma1_mem] at *
  refine ⟨?_, ?_, ?_⟩
  · simpa [hγ.1] using congrArg (ZMod.castHom hK (ZMod K)) h.a
  · simpa [hγ.2.1] using congrArg (ZMod.castHom hK (ZMod K)) h.d
  · simpa only [map_mul, map_intCast, hγ.2.2, zero_mul] using congrArg (ZMod.castHom hK (ZMod K)) h.c

open ModularGroup

theorem Twists.fricke (h : Twists u S δ) :
    δ * S⁻¹ ∈ Gamma0 N ∧ (((δ * S⁻¹) 1 1) : ZMod N) = ↑u⁻¹ := by
  simp [Gamma0_mem, Matrix.mul_apply, Fin.sum_univ_two, h.c, h.d]

/-! ### Descent on forms -/

variable [NeZero N]

def Twinned (σ : Gal(ℂ/ℚ)) (f g : Forms m N) : Prop :=
  QConjugates σ N (wt m) f g

def slashCoeff (f : Forms m N) (γ : SL(2, ℤ)) (n : ℕ) : ℂ :=
  (qExpansion N (f ∣[wt m] γ)).coeff n

theorem slashQ (f : Forms m N) (γ : SL(2, ℤ)) :
    HasQ N (f ∣[wt m] γ) (slashCoeff f γ) :=
  hasQ_gamma (slashSL γ (atGamma f))

variable {f g : Forms m N}

omit [NeZero N] in
theorem Twinned.coeff_eq (h : Twinned σ f g) (n : ℕ) : coeff g n = σ (coeff f n) := h.1 n

theorem twinned_iff :
    Twinned σ f g ↔ ∀ n, coeff g n = σ (coeff f n) := by
  refine ⟨Twinned.coeff_eq, fun hc => ?_⟩
  obtain ⟨g', h⟩ := QGalois.cusp σ f
  have : g = g' := coeff_ext (fun n _ => (hc n).trans (h.1 n).symm)
  exact this.symm ▸ h

theorem Twinned.slash (h : Twinned σ f g) (hu : Cyclo σ u) (e : Twists u γ δ) :
    HasQ N (g ∣[wt m] δ) (fun n => σ (slashCoeff f γ n)) :=
  (slashQ g δ).congr (h.2 u hu γ δ e.spec)

theorem Twinned.trace (h : Twinned σ f g) (hK : K ∣ N) (htr : TraceZero m K f) :
    TraceZero m K g := by
  obtain ⟨r, hr, γ, hm, eq⟩ := htr
  obtain ⟨u, hu⟩ := exists_cyclo σ N
  choose δ hd using fun i => twists u (γ i)
  refine ⟨r, hr, δ, fun i => (hd i).gamma1 hK (hm i), ?_⟩
  have hf := HasQ.sum (s := Finset.univ) (fun i _ => slashQ f (γ i))
  rw [eq] at hf
  refine (HasQ.sum (fun i _ => h.slash hu (hd i))).ext (HasQ.zero _) (fun n => ?_)
  rw [← map_sum, hf.coeff_zero (Nat.cast_pos.mpr (NeZero.pos N)) n, map_zero]

theorem Twinned.eigen (h : Twinned σ f g) (hu : Cyclo σ u) (e : Twists u γ δ) {z : ℂ}
    (hf : ⇑f ∣[wt m] γ = z • (f : ℍ → ℂ)) :
    ⇑g ∣[wt m] δ = σ z • (g : ℍ → ℂ) := by
  have hf' := slashQ f γ
  have hf'' := (slashQ f 1).smul z
  have hg := (h.slash hu (Twists.one _)).smul (σ z)
  rw [hf] at hf'
  rw [SlashAction.slash_one] at hf'' hg
  refine (h.slash hu e).ext hg (fun n => ?_)
  rw [hf'.unique hf'' (Nat.cast_pos.mpr (NeZero.pos N)) n, map_mul]

def chi (σ : Gal(ℂ/ℚ)) (ε : DirichletCharacter ℂ N) : DirichletCharacter ℂ N :=
  ε.ringHomComp σ

omit [NeZero N] in
theorem chi_eval (σ : Gal(ℂ/ℚ)) (ε : DirichletCharacter ℂ N) (d : ZMod N) :
    chi σ ε d = σ (ε d) := rfl

variable {ε : DirichletCharacter ℂ N}

theorem Twinned.diamond (h : Twinned σ f g) (hf : HasCharacter m f ε) :
    HasCharacter m g (chi σ ε) := by
  obtain ⟨u, hu⟩ := exists_cyclo σ N
  intro δ hδ
  obtain ⟨γ, e⟩ := twists u⁻¹ δ
  have e' : Twists u γ δ := (inv_inv u) ▸ e.flip
  rw [← e.d, chi_eval]
  exact h.eigen hu e' (hf γ (e.gamma0 hδ))

omit [NeZero N] in
theorem Twinned.hecke (h : Twinned σ f g) (hf : Hecke m ε (coeff f)) :
    Hecke m (chi σ ε) (coeff g) := by
  intro t n ht hn
  simp_rw [h.coeff_eq, chi_eval]
  rw [← map_mul, hf _ _ ht hn]
  simp only [map_sum, map_mul, map_pow, map_natCast]

theorem fricke_coeff (f : Forms m N) (n : ℕ) :
    coeff (frickeSlash N _ f) n = (N : ℂ)^(wt m - 1) * slashCoeff f S n := by
  have hf := (slashQ f S).from_scaled (wt m) (NeZero.pos N)
  rw [← slash_qsl, ← SlashAction.slash_mul, ← W_eq (NeZero.pos N), ← coe_frickeSlash] at hf
  exact hf.coeff_eq n

theorem Twinned.fricke (h : Twinned σ f g) (hu : Cyclo σ u) (hg : HasCharacter m g ε)
    (n : ℕ) :
    σ (coeff (frickeSlash N _ f) n) = (ε u)⁻¹ * coeff (frickeSlash N _ g) n := by
  obtain ⟨δ, e⟩ := twists u S
  have d : ⇑g ∣[wt m] δ = (ε u)⁻¹ • (⇑g ∣[wt m] S) := by
    rw [← map_units_inv, ← e.fricke.2, ← SL_smul_slash, ← hg _ e.fricke.1,
      ← SlashAction.slash_mul, inv_mul_cancel_right]
  have hq := h.slash hu e
  rw [d] at hq
  rw [fricke_coeff, fricke_coeff, map_mul, map_zpow₀, map_natCast,
    hq.unique ((slashQ g S).smul _) (Nat.cast_pos.mpr (NeZero.pos N)) n, mul_left_comm]

theorem trace_cancel {f : ℍ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (h : TraceZero m K (z • f)) : TraceZero m K f := by
  obtain ⟨r, hr, γ, hm, eq⟩ := h
  refine ⟨r, hr, γ, hm, ?_⟩
  simp_rw [SL_smul_slash, ← Finset.smul_sum] at eq
  exact (smul_eq_zero.mp eq).resolve_left hz


theorem Twinned.new (h : Twinned σ f g) (hg : HasCharacter m g ε) (hf : IsNew m N f) :
    IsNew m N g := by
  obtain ⟨u, hu⟩ := exists_cyclo σ N
  have h' : Twinned σ (frickeSlash N _ f) ((ε u)⁻¹ • frickeSlash N _ g) := by
    rw [twinned_iff]
    intro n
    rw [coeff_smul, h.fricke hu hg]
  intro p hp hd
  have e := Nat.div_dvd_of_dvd hd
  have hz := inv_ne_zero (MulChar.apply_ne_zero_iff (χ := ε) |>.mpr u.isUnit)
  exact ⟨h.trace e (hf p hp hd).1, trace_cancel hz (h'.trace e (hf p hp hd).2)⟩

/-! ### Newform descent -/

def twinForm (σ : Gal(ℂ/ℚ)) (f : Forms m N) : Forms m N :=
  Classical.choose (QGalois.cusp σ f)

theorem twinned_twin (σ : Gal(ℂ/ℚ)) (f : Forms m N) :
    Twinned σ f (twinForm σ f) := Classical.choose_spec (QGalois.cusp σ f)

variable (σ) (F : Newform m)

abbrev twin : Newform m where
  level := F.level
  positive := F.positive
  form := twinForm σ F.form
  eps := chi σ F.eps
  normalized := by rw [(twinned_twin _ _).coeff_eq, F.normalized, map_one]
  diamond := (twinned_twin _ _).diamond F.diamond
  hecke := (twinned_twin _ _).hecke F.hecke
  isNew := (twinned_twin _ _).new ((twinned_twin _ _).diamond F.diamond) F.isNew

theorem twin_a (n : ℕ) : (twin σ F).a n = σ (F.a n) :=
  (twinned_twin _ _).coeff_eq n

theorem gal_eq : F.gal σ = twin σ F := by
  have h : (F.gal σ).level = F.level ∧ ∀ n, (F.gal σ).a n = σ (F.a n) :=
    Classical.epsilon_spec (p := fun G : Newform m => G.level = F.level ∧ ∀ n, G.a n = σ (F.a n))
      ⟨twin σ F, rfl, twin_a σ F⟩
  exact coeff_injective m (funext fun n => (h.2 n).trans (twin_a σ F n).symm)

theorem twin_eps (p : ℕ) : (twin σ F).eps p = σ (F.eps p) := rfl

open Modular.Newform (conjQ)

theorem twin_bar_eps : (twin conjQ F).eps = F.eps⁻¹ := by
  change chi conjQ F.eps = _
  ext u
  rw [chi_eval, inv_eps_eval]
  exact F.eps_conj _

theorem twin_bar_good {p : ℕ} (hp : p.Prime) (hc : ¬ p ∣ F.level) :
    (twin conjQ F).a p = (F.eps p)⁻¹ * F.a p :=
  (twin_a _ _ _).trans (F.conjugate_prime hp hc)

theorem bar_gal : F.bar.gal σ = (F.gal σ).bar := by
  unfold Newform.bar
  rw [gal_eq, gal_eq, gal_eq, gal_eq]
  apply strong
  filter_upwards [eventually_coprime F.positive] with p hp'
  intro hp
  have hc := hp.coprime_iff_not_dvd.mp (hp' hp)
  constructor
  · rw [twin_a, twin_bar_good F hp hc, twin_bar_good (twin σ F) hp hc, twin_eps, twin_a,
      map_mul, map_inv₀]
  · change (twin σ (twin conjQ F)).eps (p : ℕ) = (twin conjQ (twin σ F)).eps (p : ℕ)
    rw [twin_eps, twin_bar_eps, twin_bar_eps, inv_eps_eval, inv_eps_eval, twin_eps, map_inv₀]

theorem fricke_op {p : ℕ} (hp : p.Prime) (hc : ¬ p ∣ F.level) :
    op m F.eps⁻¹ p (F ∣[wt m] W F.level) = (twin conjQ F).a p • (⇑F ∣[wt m] W F.level) := by
  rw [twin_bar_good F hp hc, mul_smul, eq_inv_smul_iff₀ (F.eps_ne_zero hp hc),
    ← op_W F.diamond F.positive (hp.coprime_iff_not_dvd.mpr hc), F.op_eq hp.pos,
    rat_smul_slash (pos_W F.positive)]

theorem fricke_line :
    fricke m F.level F = coeff (fricke m F.level F) 1 • (F.bar : ℍ → ℂ) := by
  rw [Newform.bar, gal_eq]
  refine congrArg DFunLike.coe ((twin conjQ F).eigen_line (frickeSlash F.level _ F.form) ?_ ?_)
  · rw [twin_bar_eps]
    exact F.diamond.slash_W F.positive
  · rw [twin_bar_eps]
    filter_upwards [eventually_coprime F.positive] with p hp'
    intro hp
    exact recurs_of_op (hasQ _) hp _ (fricke_op F hp (hp.coprime_iff_not_dvd.mp (hp' hp)))

theorem fricke_unit : coeff (fricke m F.level F) 1 ≠ 0 := by
  intro h
  have eq := fricke_line F
  rw [h, zero_smul, fricke_eq] at eq
  exact F.ne_zero (by
    rw [← SlashAction.slash_one (G := G) (wt m) (F : ℍ → ℂ), ← mul_inv_cancel (W F.level),
      SlashAction.slash_mul, eq, SlashAction.zero_slash])

theorem algebraic_aux (z : ℂ) (b : Newform m → ℕ → ℂ)
    (h : ∀ σ : Gal(ℂ/ℚ), ∃ a : ℕ, σ z = b (twin σ F) a) : z ∈ qbar := by
  apply mem_algebraicClosure_iff.mpr
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  apply Fields.isAlgebraic_of_countable_orbit
  have hc := (finite_newforms m F.level).countable.biUnion (fun G _ => Set.countable_range (b G))
  apply hc.mono
  rintro _ ⟨σ, rfl⟩
  obtain ⟨a, ha⟩ := h σ
  exact Set.mem_biUnion (show (twin σ F).level = F.level from rfl) ⟨a, ha.symm⟩

theorem algebraic_coeff (n : ℕ) : F.a n ∈ qbar :=
  algebraic_aux F _ Newform.a (fun σ => ⟨n, (twin_a σ F n).symm⟩)

theorem fricke_gal (a : ℕ) (ha : ∀ z : ℂ, z ^ F.level = 1 → σ z = z ^ a) (n : ℕ) :
    σ (coeff (fricke m F.level F) n) = ((twin σ F).eps a)⁻¹ *
      coeff (fricke m F.level (twin σ F)) n := by
  obtain ⟨u, hu⟩ := exists_cyclo σ F.level
  rw [← hu.eq_cast ha]
  exact (twinned_twin σ F.form).fricke hu (twin σ F).diamond n

theorem algebraic_fricke (n : ℕ) : coeff (fricke m F.level F) n ∈ qbar := by
  refine algebraic_aux F _ (fun G a => (G.eps a)⁻¹ * coeff (fricke m G.level G) n) (fun σ => ?_)
  obtain ⟨u, hu⟩ := exists_cyclo σ F.level
  exact ⟨_, fricke_gal σ F _ hu n⟩

end Descent
open Descent

theorem Theory.assemblyStep : Theory where
  a_injective := fun h => coeff_injective _ h
  strong := Weight.strong
  finite := finite_newforms
  gal_level σ f := by rw [gal_eq]
  gal_a σ f n := by rw [gal_eq, twin_a]
  gal_eps σ f d := by rw [gal_eq]; rfl
  algebraic := algebraic_coeff
  gal_bar σ := bar_gal σ
  conjugate f _ hp := f.conjugate_prime hp
  fricke_line f := ⟨_, fricke_unit f, Descent.fricke_line f⟩
  containment σ f g h := by
    use coeff g 1
    rw [gal_eq]
    refine (hasQ g).ext ((hasQ _).smul _) (fun n => ?_)
    rw [h.coeff g _ (chi_eval _ _) n, ← twin_a, mul_comm]

local instance : Theory := Theory.assemblyStep

namespace Newform
open Function.Periodic
variable (f : Newform m)
open Theory

variable (σ σ' : Gal(ℂ/ℚ))

theorem gal_one : f.gal 1 = f :=
  a_injective (funext (gal_a 1 f))

theorem gal_mul : f.gal (σ * σ') = (f.gal σ').gal σ := by
  apply a_injective
  funext n
  rw [gal_a, gal_a, gal_a, AlgEquiv.mul_apply]

theorem finite_gal : (Set.range fun σ => f.gal σ).Finite :=
  (finite m f.level).subset <| Set.range_subset_iff.mpr fun σ => gal_level σ f

theorem bar_a (n : ℕ) : f.bar.a n = conj (f.a n) := gal_a _ f n

theorem bar_level : f.bar.level = f.level := gal_level _ f

theorem bar_bar : f.bar.bar = f := by
  apply a_injective
  funext n
  rw [bar_a, bar_a, starRingEnd_self_apply]

theorem bar_apply {z w : ℍ} (h : (w : ℂ) = -conj (z : ℂ)) :
    f.bar w = conj (f z) := by
  have qw : qParam 1 w = conj (qParam 1 z) := by
    simp [h, qParam, ← Complex.exp_conj, map_ofNat]
  refine (f.bar.hasSum w).unique ?_
  simp_rw [bar_a, qw, ← map_pow, ← map_mul]
  rw [Complex.hasSum_conj, starRingEnd_self_apply]
  exact f.hasSum z

end Newform

end Weight

end OAI.NumberTheory.Transcendence.MixedTate.Modular
