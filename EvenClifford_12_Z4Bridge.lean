import EvenClifford_10_GroupIso

/-!
# EvenClifford_12_Z4Bridge

Standalone Lean 4 (`Init` only, zero Mathlib, zero `sorry`, zero custom axioms)
arithmetic bridge aligning `(matrixToModel m hm X).z4` with mod-4 residue classes
and `z4Invariant m X` via `tailAntiParitySum m X`.
-/

namespace EvenClifford12Z4Bridge

open EvenClifford01a
open EvenClifford05ExactQuotient
open EvenClifford08GroupLawAndHigher
open EvenClifford10GroupIso

/-- Arithmetic packing of a parity bit `a0 ∈ {0, 1}` and carry bit `t ∈ {0, 1}`
    into `Fin 4`, matching the `z4` field of `syndromeToModel`. -/
def packZ4 (a0 t : Bool) : Fin 4 :=
  ⟨(b2n a0 + 2 * b2n t) % 4, Nat.mod_lt _ (by omega)⟩

/-- `packZ4` agrees definitionally with the `z4` coordinate of `syndromeToModel`. -/
theorem syndromeToModel_z4_eq_packZ4 (m : Nat) (hm : 1 ≤ m) (b : BitSyndrome m) :
    (syndromeToModel m hm b).z4 = packZ4 (b.antiBit ⟨0, by omega⟩) b.tauBit :=
  rfl

/-- Values of `packZ4` match `b2n a0 + 2 * b2n t` without wraparound modulo `4`. -/
theorem packZ4_val (a0 t : Bool) :
    (packZ4 a0 t).val = b2n a0 + 2 * b2n t := by
  cases a0 <;> cases t <;> decide

/-- Exact bit recovery from `packZ4`, matching `modelToSyndrome`. -/
theorem packZ4_unpack (a0 t : Bool) :
    decide ((packZ4 a0 t).val % 2 = 1) = a0 ∧
    decide (2 ≤ (packZ4 a0 t).val) = t := by
  cases a0 <;> cases t <;> decide

/-- Criterion identifying `packZ4 a0 t` with the nonnegative mod-4 residue of `z : Int`. -/
theorem packZ4_eq_intMod4 (a0 t : Bool) (z : Int)
    (hz : z % 4 = ((b2n a0 + 2 * b2n t : Nat) : Int)) :
    packZ4 a0 t =
      ⟨(z % 4).toNat, by
        have _hge : 0 ≤ z % 4 := Int.emod_nonneg _ (by omega)
        have _hlt : z % 4 < 4 := Int.emod_lt_of_pos _ (by omega)
        omega⟩ := by
  apply Fin.ext
  dsimp only
  rw [packZ4_val, hz]
  cases a0 <;> cases t <;> decide

/-- Left inverse of `packZ4_unpack`: every `x : Fin 4` is recovered from its two bits. -/
theorem packZ4_of_bits (x : Fin 4) :
    packZ4 (decide (x.val % 2 = 1)) (decide (2 ≤ x.val)) = x := by
  have hbits :
      b2n (decide (0 % 2 = 1)) + 2 * b2n (decide (2 ≤ 0)) = 0 ∧
      b2n (decide (1 % 2 = 1)) + 2 * b2n (decide (2 ≤ 1)) = 1 ∧
      b2n (decide (2 % 2 = 1)) + 2 * b2n (decide (2 ≤ 2)) = 2 ∧
      b2n (decide (3 % 2 = 1)) + 2 * b2n (decide (2 ≤ 3)) = 3 := by
    decide
  rcases x with ⟨v, hv⟩
  apply Fin.ext
  rw [packZ4_val]
  dsimp only
  match v, hv with
  | 0, _ => exact hbits.1
  | 1, _ => exact hbits.2.1
  | 2, _ => exact hbits.2.2.1
  | 3, _ => exact hbits.2.2.2
  | v + 4, hv => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 4 v) hv)

/-- Exact equality between `(matrixToModel m hm X).z4` and `z4Invariant m X`
    for all `1 ≤ m` (including odd tails). -/
theorem matrixToModel_z4_eq_z4Invariant (m : Nat) (hm : 1 ≤ m) (X : Mat (2 * m)) :
    (matrixToModel m hm X).z4 = z4Invariant m X := by
  have hm0 : 0 < m := by omega
  rw [show (matrixToModel m hm X).z4 =
        packZ4 ((decodeBitSyndrome m X).antiBit ⟨0, hm0⟩)
               (decodeBitSyndrome m X).tauBit from
      syndromeToModel_z4_eq_packZ4 m hm (decodeBitSyndrome m X)]
  apply packZ4_eq_intMod4
  have hb : ∀ b : Bool, (b2n b : Int) = boolToInt b := by
    intro b; cases b <;> rfl
  let head : Int := X ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩ % 2
  have hhead :
      (b2n ((decodeBitSyndrome m X).antiBit ⟨0, hm0⟩) : Int) = head := by
    rw [hb]
    dsimp only [decodeBitSyndrome, head]
    exact boolToInt_isOddInt _
  have htauBit :
      (b2n (decodeBitSyndrome m X).tauBit : Int) =
        boolToInt ((tauM m X - antiParitySum m X) % 4 == 2) := by
    rw [hb]
    dsimp only [decodeBitSyndrome]
    rw [ite_eq_left hm0]
  have hsplit : antiParitySum m X = head + tailAntiParitySum m X :=
    antiParitySum_eq_head_add_tail m hm X
  have hhead_range : head = 0 ∨ head = 1 := by
    have hge : 0 ≤ head := Int.emod_nonneg _ (by omega)
    have hlt : head < 2 := Int.emod_lt_of_pos _ (by omega)
    omega
  rw [Int.natCast_add, Int.natCast_mul, hhead, htauBit]
  change (tauM m X - tailAntiParitySum m X) % 4 =
    head + (2 : Int) * boolToInt ((tauM m X - antiParitySum m X) % 4 == 2)
  rcases tauM_sub_antiParitySum_mod4 m X with h0 | h2 <;>
  · have hbeq :
        ((tauM m X - antiParitySum m X) % 4 == 2) =
          decide ((tauM m X - antiParitySum m X) % 4 = 2) := rfl
    rw [hbeq]
    rcases hhead_range with hh0 | hh1 <;> simp [h0, h2, hh0, hh1, boolToInt] <;> omega

/-- Linear projection `X ↦ tauM m X mod 4` into `Fin 4`, free of `tailAntiCarry`. -/
def tauMod4Hom (m : Nat) (X : Mat (2 * m)) : Fin 4 :=
  ⟨(tauM m X % 4).toNat, by
    have _hge : 0 ≤ tauM m X % 4 := Int.emod_nonneg _ (by omega)
    have _hlt : tauM m X % 4 < 4 := Int.emod_lt_of_pos _ (by omega)
    omega⟩

/-- Unconditional additivity of `tauMod4Hom` under `matAdd`. -/
theorem tauMod4Hom_matAdd (m : Nat) (X Y : Mat (2 * m)) :
    tauMod4Hom m (matAdd X Y) = addFin4 (tauMod4Hom m X) (tauMod4Hom m Y) := by
  have htau := tauM_add m X Y
  have hX : ((tauM m X % 4).toNat : Int) = tauM m X % 4 :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hY : ((tauM m Y % 4).toNat : Int) = tauM m Y % 4 :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hXY : ((tauM m (matAdd X Y) % 4).toNat : Int) = tauM m (matAdd X Y) % 4 :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  apply Fin.ext
  change (tauM m (matAdd X Y) % 4).toNat =
    ((tauM m X % 4).toNat + (tauM m Y % 4).toNat) % 4
  omega

/-- Exact mod-4 defect relating the linear homomorphism `tauMod4Hom`
    to `z4Invariant` via `tailAntiParitySum`. -/
theorem tauMod4Hom_eq_z4Invariant_add_tail (m : Nat) (X : Mat (2 * m)) :
    tauMod4Hom m X =
      addFin4 (z4Invariant m X)
        ⟨(tailAntiParitySum m X % 4).toNat, by
          have _hge : 0 ≤ tailAntiParitySum m X % 4 := Int.emod_nonneg _ (by omega)
          have _hlt : tailAntiParitySum m X % 4 < 4 := Int.emod_lt_of_pos _ (by omega)
          omega⟩ := by
  have hT : ((tauM m X % 4).toNat : Int) = tauM m X % 4 :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hZ : (((tauM m X - tailAntiParitySum m X) % 4).toNat : Int) =
      (tauM m X - tailAntiParitySum m X) % 4 :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hP : ((tailAntiParitySum m X % 4).toNat : Int) =
      tailAntiParitySum m X % 4 :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  apply Fin.ext
  change (tauM m X % 4).toNat =
    (((tauM m X - tailAntiParitySum m X) % 4).toNat +
      (tailAntiParitySum m X % 4).toNat) % 4
  omega

end EvenClifford12Z4Bridge
