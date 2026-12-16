module

public import MixedDerivatives.JetRing

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset


namespace Jet
open PowerSeries
variable {R K : Type*} [CommRing R] [Field K] {p : ℕ}
local notation "cf" => PowerSeries.coeff

def descend {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (q : A →+ B) (hq : Function.Surjective q)
    (f : A →+ C) (hf : ∀ a, q a = 0 → f a = 0) :
    {g : B →+ C // ∀ a, g (q a) = f a} := by
  have hr := Function.rightInverse_surjInv hq
  let g := fun b => f (Function.surjInv hq b)
  have hg (a : A) : g (q a) = f a := by
    have h := hf (Function.surjInv hq (q a)-a) (by rw [map_sub,hr,sub_self])
    rw [map_sub,sub_eq_zero] at h
    exact h
  refine ⟨⟨⟨g,?_⟩,?_⟩,hg⟩
  · simpa using hg 0
  · intro b b'
    obtain ⟨u,rfl⟩ := hq b
    obtain ⟨v,rfl⟩ := hq b'
    change g (q u+q v) = g (q u)+g (q v)
    rw [← map_add,hg,hg,hg,map_add]

def reader (R : Type*) [CommRing R] (p k : ℕ) (hk : k < p^2) :
    {g : S R p →+ S R p // ∀ a, g (cut p a) = c p (cf k a)} :=
  descend (cut (R:=R) p).toAddMonoidHom (onto R p)
    ((c (R:=R) p).toAddMonoidHom.comp (PowerSeries.coeff (R:=R) k).toAddMonoidHom)
    (fun _ ha => c_zero (dropped ha hk))

def read (R : Type*) [CommRing R] (hp : p.Prime) : S R p →+ S R p :=
  (reader R p (p^2-1) (by have := pow_pos hp.pos 2; omega)).1

theorem read_cut (hp : p.Prime) (x : R⟦X⟧) :
    read R hp (cut p x) = c p (cf (p^2-1) x) :=
  (reader R p (p^2-1) (by have := pow_pos hp.pos 2; omega)).2 x

theorem read_diff (hp : p.Prime) (u : S R p) : read R hp (diff R p u) = 0 := by
  obtain ⟨f,rfl⟩ := onto R p u
  rw [diff_cut,read_cut,coeff_derivative,← Nat.cast_add_one,
    Nat.sub_add_cancel (pow_pos hp.pos 2),Nat.cast_pow,map_mul,map_pow,
    map_natCast,square_zero,mul_zero]

structure Reduction (R K : Type*) [CommRing R] [Field K] (p : ℕ) where
  map : R →+* K
  onto : Function.Surjective map
  kernel : ∀ a, map a = 0 ↔ (p:R) ∣ a

variable (r : Reduction R K p)

def transferPair :
    {g : K →+ S R p // ∀ a, g (r.map a) = p * c p a} := by
  let f : R →+ S R p := p • (c (R:=R) p).toAddMonoidHom
  have h (a : R) : f a = p * c p a := by simp [f,nsmul_eq_mul]
  have hf (a : R) (ha : r.map a = 0) : f a = 0 := by
    obtain ⟨b,rfl⟩ := (r.kernel a).mp ha
    rw [h,map_mul,map_natCast,← mul_assoc,← sq,square_zero,zero_mul]
  let u := descend r.map.toAddMonoidHom r.onto f hf
  exact ⟨u.1,fun a => (u.2 a).trans (h a)⟩

def transfer (r : Reduction R K p) : K →+ S R p := (transferPair r).1

theorem transfer_map (a : R) : transfer r (r.map a) = p * c p a := (transferPair r).2 a

def eval (r : Reduction R K p) (hp : p.Prime) : S R p →+* K :=
  Ideal.Quotient.lift _ (r.map.comp constantCoeff) (by
    intro v hv
    have hh : cut p v = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hv
    rw [RingHom.comp_apply,← coeff_zero_eq_constantCoeff_apply,r.kernel]
    exact (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans (dropped hh (pow_pos hp.pos 2)))

theorem eval_cut (hp : p.Prime) (x : R⟦X⟧) :
    eval r hp (cut p x) = r.map (constantCoeff x) := rfl
end Jet

end MixedDerivatives
