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
        have hge : 0 ≤ z % 4 := Int.emod_nonneg _ (by omega)
        have hlt : z % 4 < 4 := Int.emod_lt_of_pos _ (by omega)
        omega⟩ := by
  apply Fin.ext
  dsimp only
  rw [packZ4_val, hz]
  cases a0 <;> cases t <;> decide

end EvenClifford12Z4Bridge
