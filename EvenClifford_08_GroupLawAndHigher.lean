-- EvenClifford_08_GroupLawAndHigher.lean | Блок 1 (испр.): isOddInt_add .. end EvenClifford08GroupLawAndHigher
import EvenClifford_05_ExactQuotient

namespace EvenClifford08GroupLawAndHigher

open EvenClifford01a
open EvenClifford05ExactQuotient

theorem isOddInt_add (a b : Int) :
    isOddInt (a + b) = xor (isOddInt a) (isOddInt b) := by
  unfold isOddInt
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · have hab : (a + b) % 2 = 0 := by omega
    rw [ha, hb, hab]; rfl
  · have hab : (a + b) % 2 = 1 := by omega
    rw [ha, hb, hab]; rfl
  · have hab : (a + b) % 2 = 1 := by omega
    rw [ha, hb, hab]; rfl
  · have hab : (a + b) % 2 = 0 := by omega
    rw [ha, hb, hab]; rfl

theorem isOddInt_self_add (a : Int) : isOddInt (a + a) = false := by
  rw [isOddInt_add]
  cases isOddInt a <;> rfl

theorem decode_pairUpper_add (m : Nat) (X Y : Mat (2 * m)) (u v : Fin m) :
    (decodeBitSyndrome m (matAdd X Y)).pairUpper u v =
      xor ((decodeBitSyndrome m X).pairUpper u v)
          ((decodeBitSyndrome m Y).pairUpper u v) := by
  dsimp only [decodeBitSyndrome]
  by_cases huv : u.val < v.val
  · rw [ite_eq_left huv, ite_eq_left huv, ite_eq_left huv]
    let xu : Fin (2 * m) := ⟨u.val, by omega⟩
    let xv : Fin (2 * m) := ⟨v.val, by omega⟩
    change isOddInt ((X xu xv + Y xu xv) - (X (comp xu) (comp xv) + Y (comp xu) (comp xv))) =
      xor (isOddInt (X xu xv - X (comp xu) (comp xv)))
          (isOddInt (Y xu xv - Y (comp xu) (comp xv)))
    have hsplit :
        (X xu xv + Y xu xv) - (X (comp xu) (comp xv) + Y (comp xu) (comp xv)) =
        (X xu xv - X (comp xu) (comp xv)) + (Y xu xv - Y (comp xu) (comp xv)) := by omega
    rw [hsplit]
    exact isOddInt_add _ _
  · rw [ite_eq_right huv, ite_eq_right huv, ite_eq_right huv]; rfl

theorem decode_pairCross_add (m : Nat) (X Y : Mat (2 * m)) (u v : Fin m) :
    (decodeBitSyndrome m (matAdd X Y)).pairCross u v =
      xor ((decodeBitSyndrome m X).pairCross u v)
          ((decodeBitSyndrome m Y).pairCross u v) := by
  dsimp only [decodeBitSyndrome]
  by_cases huv : u.val < v.val
  · rw [ite_eq_left huv, ite_eq_left huv, ite_eq_left huv]
    let xu : Fin (2 * m) := ⟨u.val, by omega⟩
    let xv : Fin (2 * m) := ⟨v.val, by omega⟩
    change isOddInt ((X xu (comp xv) + Y xu (comp xv)) - (X (comp xu) xv + Y (comp xu) xv)) =
      xor (isOddInt (X xu (comp xv) - X (comp xu) xv))
          (isOddInt (Y xu (comp xv) - Y (comp xu) xv))
    have hsplit :
        (X xu (comp xv) + Y xu (comp xv)) - (X (comp xu) xv + Y (comp xu) xv) =
        (X xu (comp xv) - X (comp xu) xv) + (Y xu (comp xv) - Y (comp xu) xv) := by omega
    rw [hsplit]
    exact isOddInt_add _ _
  · rw [ite_eq_right huv, ite_eq_right huv, ite_eq_right huv]; rfl

theorem decode_antiBit_add (m : Nat) (X Y : Mat (2 * m)) (u : Fin m) :
    (decodeBitSyndrome m (matAdd X Y)).antiBit u =
      xor ((decodeBitSyndrome m X).antiBit u)
          ((decodeBitSyndrome m Y).antiBit u) := by
  dsimp only [decodeBitSyndrome, matAdd]
  exact isOddInt_add _ _

-- EvenClifford_08_GroupLawAndHigher.lean | Блок 3 (фикс строки 197): antiCarryBool .. end EvenClifford08GroupLawAndHigher
def antiCarryBool (m : Nat) (a b : Fin m → Bool) : Bool :=
  (sumNat m (fun k =>
    if hk : k < m then
      if a ⟨k, hk⟩ && b ⟨k, hk⟩ then (1 : Int) else 0
    else 0)) % 2 == 1

def syndromeAdd (m : Nat) (b₁ b₂ : BitSyndrome m) : BitSyndrome m where
  pairUpper u v := xor (b₁.pairUpper u v) (b₂.pairUpper u v)
  pairCross u v := xor (b₁.pairCross u v) (b₂.pairCross u v)
  antiBit u := xor (b₁.antiBit u) (b₂.antiBit u)
  tauBit := xor (xor b₁.tauBit b₂.tauBit) (antiCarryBool m b₁.antiBit b₂.antiBit)

private theorem ite_bool_eq_ite_prop (b : Bool) (P : Prop) [Decidable P]
    (h : b = true ↔ P) :
    (if b then (1 : Int) else 0) = (if P then 1 else 0) := by
  cases b
  · have hnp : ¬P := fun hp => Bool.false_ne_true (h.mpr hp)
    rw [ite_eq_right hnp]
    rfl
  · have hp : P := h.mp rfl
    rw [ite_eq_left hp]
    rfl

theorem antiCarryBool_decode_eq (m : Nat) (X Y : Mat (2 * m)) :
    antiCarryBool m (decodeBitSyndrome m X).antiBit (decodeBitSyndrome m Y).antiBit =
      isOddInt (antiCarry m X Y) := by
  unfold antiCarryBool isOddInt antiCarry
  have hsum :
      sumNat m (fun k =>
        if hk : k < m then
          if (decodeBitSyndrome m X).antiBit ⟨k, hk⟩ &&
             (decodeBitSyndrome m Y).antiBit ⟨k, hk⟩ then (1 : Int) else 0
        else 0) =
      sumNat m (fun k =>
        if hk : k < m then
          if X ⟨k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩ % 2 = 1 ∧
             Y ⟨k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩ % 2 = 1 then (1 : Int) else 0
        else 0) := by
    apply sumNat_congr
    intro k hk
    rw [dite_eq_left hk, dite_eq_left hk]
    apply ite_bool_eq_ite_prop
    dsimp only [decodeBitSyndrome, isOddInt]
    simp only [Bool.and_eq_true, beq_iff_eq]
  rw [hsum]

theorem decodeBitSyndrome_matAdd (m : Nat) (X Y : Mat (2 * m)) :
    decodeBitSyndrome m (matAdd X Y) =
      syndromeAdd m (decodeBitSyndrome m X) (decodeBitSyndrome m Y) := by
  cases hxy : decodeBitSyndrome m (matAdd X Y) with
  | mk uXY cXY aXY tXY =>
    dsimp only [syndromeAdd]
    congr 1
    · funext u v
      have h := decode_pairUpper_add m X Y u v
      rw [hxy] at h; exact h
    · funext u v
      have h := decode_pairCross_add m X Y u v
      rw [hxy] at h; exact h
    · funext u
      have h := decode_antiBit_add m X Y u
      rw [hxy] at h; exact h
    · have h := decode_tauBit_add m X Y
      rw [hxy, ← antiCarryBool_decode_eq m X Y] at h; exact h

#print axioms decodeBitSyndrome_matAdd
end EvenClifford08GroupLawAndHigher
