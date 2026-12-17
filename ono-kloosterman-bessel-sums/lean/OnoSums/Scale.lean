module

public import OnoSums.Units

@[expose] public section
noncomputable section
namespace OnoSums

open Real Finset
variable {N j : ℕ} [NeZero N] [NeZero j]

theorem char_scale (x : ZMod (N*j)) :
    ZMod.stdAddChar ((N : ZMod (N*j)) * x) =
    ZMod.stdAddChar (ZMod.castHom (dvd_mul_left j N) (ZMod j) x) := by
  obtain ⟨a,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast,← Nat.cast_mul,ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,
    ZMod.toCircle_natCast,ZMod.toCircle_natCast]
  push_cast
  congr 1
  have : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have : (j:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne j
  field_simp

theorem phase_map (a b : ℕ) (x : (ZMod (N*j))ˣ) :
    ZMod.stdAddChar (phase .modified (N*a) (N*b) x) =
    ZMod.stdAddChar (phase .modified a b (ZMod.unitsMap (dvd_mul_left j N) x)) := by
  have h : phase .modified (N*a) (N*b) x = (N:ZMod (N*j)) * phase .modified a b x := by
    simp only [phase,Nat.cast_mul]
    ring
  rw [h,char_scale]
  congr 1
  simp only [phase,map_add,map_mul,map_neg,map_natCast,← map_inv]
  rfl

theorem kloosterman_scale (a b : ℕ) :
    (j.totient : ℝ) * kloosterman .modified (N*a) (N*b) (N*j) =
    ((N*j).totient : ℝ) * kloosterman .modified a b j := by
  rw [kloosterman,dite_eq_left (NeZero.pos (N*j)),kloosterman,dite_eq_left (NeZero.pos j)]
  have eq := equal_fibers _ (ZMod.unitsMap_surjective (dvd_mul_left j N))
    (fun y => (ZMod.stdAddChar (phase .modified a b y)).re)
  simp only [ZMod.card_units_eq_totient] at eq
  simpa only [phase_map] using eq

theorem first_char (a b : ℕ) :
    kloosterman .modified (N*a) (N*b) N = N.totient := by
  rw [kloosterman,dite_eq_left (NeZero.pos N)]
  simp [phase,ZMod.card_units_eq_totient]

end OnoSums
