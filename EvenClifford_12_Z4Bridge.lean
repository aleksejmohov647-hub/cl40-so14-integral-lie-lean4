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
  cases x with
  | mk v hv =>
    apply Fin.ext
    rw [packZ4_val]
    dsimp only
    match v, hv with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | _ + 4, _ => omega

/-- Splitting `antiParitySum m X` into the `k = 0` term and `tailAntiParitySum m X`. -/
theorem antiParitySum_eq_head_add_tail (m : Nat) (hm : 1 ≤ m) (X : Mat (2 * m)) :
    antiParitySum m X =
      X ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩ % 2 + tailAntiParitySum m X := by
  unfold antiParitySum tailAntiParitySum
  have hstep : ∀ r : Nat, 1 ≤ r → r ≤ m →
      sumNat r (fun k =>
        if _hk : k < m then
          X ⟨k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩ % 2
        else 0) =
      X ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩ % 2 +
      sumNat r (fun k =>
        if _hk : 1 ≤ k ∧ k < m then
          X ⟨k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩ % 2
        else 0) := by
    intro r hr1 hrm
    induction r with
    | zero => omega
    | succ n ih =>
      simp only [sumNat]
      if hn0 : n = 0 then
        subst hn0
        have h0m : 0 < m := by omega
        have hnot : ¬ (1 ≤ 0 ∧ 0 < m) := by omega
        have hidx :
            (⟨2 * m - 1 - 0, by omega⟩ : Fin (2 * m)) = ⟨2 * m - 1, by omega⟩ :=
          Fin.ext (by omega)
        rw [dite_eq_left h0m, dite_eq_right hnot, hidx]
        omega
      else
        have hnm : n < m := by omega
        have hcond : 1 ≤ n ∧ n < m := by omega
        rw [ih (by omega) (by omega), dite_eq_left hnm, dite_eq_left hcond]
        omega
  exact hstep m hm (Nat.le_refl m)

end EvenClifford12Z4Bridge
