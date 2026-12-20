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

#print axioms decode_antiBit_add
end EvenClifford08GroupLawAndHigher
