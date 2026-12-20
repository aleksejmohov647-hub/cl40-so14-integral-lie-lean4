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

-- EvenClifford_08_GroupLawAndHigher.lean | Блок 2 (фикс строк 84 и 148): antiCarry .. end EvenClifford08GroupLawAndHigher
def antiCarry (m : Nat) (X Y : Mat (2 * m)) : Int :=
  sumNat m (fun k =>
    if hk : k < m then
      if X ⟨k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩ % 2 = 1 ∧
         Y ⟨k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩ % 2 = 1 then 1 else 0
    else 0)

theorem antiParitySum_add_carry (m : Nat) (X Y : Mat (2 * m)) :
    antiParitySum m X + antiParitySum m Y =
      antiParitySum m (matAdd X Y) + 2 * antiCarry m X Y := by
  unfold antiParitySum antiCarry matAdd
  have hstep : ∀ r, r ≤ m →
      sumNat r (fun k => if hk : k < m then X ⟨k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩ % 2 else 0) +
      sumNat r (fun k => if hk : k < m then Y ⟨k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩ % 2 else 0) =
      sumNat r (fun k => if hk : k < m then
        (X ⟨k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩ +
         Y ⟨k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩) % 2 else 0) +
      2 * sumNat r (fun k => if hk : k < m then
        if X ⟨k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩ % 2 = 1 ∧
           Y ⟨k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩ % 2 = 1 then (1 : Int) else 0
        else 0) := by
    intro r hr
    induction r with
    | zero => unfold sumNat; omega
    | succ n ih =>
        have hn : n < m := by omega
        simp only [sumNat, hn, dite_true]
        have hprev := ih (by omega)
        have hcell : ∀ a b : Int,
            a % 2 + b % 2 = (a + b) % 2 + 2 * (if a % 2 = 1 ∧ b % 2 = 1 then (1 : Int) else 0) := by
          intro a b
          by_cases h1 : a % 2 = 1 ∧ b % 2 = 1
          · rw [ite_eq_left h1]; omega
          · rw [ite_eq_right h1]; omega
        have hc := hcell
          (X ⟨n, by omega⟩ ⟨2 * m - 1 - n, by omega⟩)
          (Y ⟨n, by omega⟩ ⟨2 * m - 1 - n, by omega⟩)
        omega
  exact hstep m (Nat.le_refl m)

private theorem tauBit_step_mod4 (dx dy c : Int)
    (hX : dx % 4 = 0 ∨ dx % 4 = 2) (hY : dy % 4 = 0 ∨ dy % 4 = 2) :
    ((dx + dy + 2 * c) % 4 == 2) = xor (xor (dx % 4 == 2) (dy % 4 == 2)) (isOddInt c) := by
  unfold isOddInt
  have hc : c % 2 = 0 ∨ c % 2 = 1 := by omega
  rcases hX with hx | hx <;> rcases hY with hy | hy <;> rcases hc with hc | hc
  · have hxy : (dx + dy + 2 * c) % 4 = 0 := by omega
    rw [hx, hy, hc, hxy]; rfl
  · have hxy : (dx + dy + 2 * c) % 4 = 2 := by omega
    rw [hx, hy, hc, hxy]; rfl
  · have hxy : (dx + dy + 2 * c) % 4 = 2 := by omega
    rw [hx, hy, hc, hxy]; rfl
  · have hxy : (dx + dy + 2 * c) % 4 = 0 := by omega
    rw [hx, hy, hc, hxy]; rfl
  · have hxy : (dx + dy + 2 * c) % 4 = 2 := by omega
    rw [hx, hy, hc, hxy]; rfl
  · have hxy : (dx + dy + 2 * c) % 4 = 0 := by omega
    rw [hx, hy, hc, hxy]; rfl
  · have hxy : (dx + dy + 2 * c) % 4 = 0 := by omega
    rw [hx, hy, hc, hxy]; rfl
  · have hxy : (dx + dy + 2 * c) % 4 = 2 := by omega
    rw [hx, hy, hc, hxy]; rfl

theorem decode_tauBit_add (m : Nat) (X Y : Mat (2 * m)) :
    (decodeBitSyndrome m (matAdd X Y)).tauBit =
      xor (xor ((decodeBitSyndrome m X).tauBit) ((decodeBitSyndrome m Y).tauBit))
          (isOddInt (antiCarry m X Y)) := by
  dsimp only [decodeBitSyndrome]
  by_cases hm : 0 < m
  · rw [ite_eq_left hm, ite_eq_left hm, ite_eq_left hm]
    have htau := tauM_add m X Y
    have hcar := antiParitySum_add_carry m X Y
    have hlin :
        tauM m (matAdd X Y) - antiParitySum m (matAdd X Y) =
          (tauM m X - antiParitySum m X) + (tauM m Y - antiParitySum m Y) +
            2 * antiCarry m X Y := by omega
    rw [hlin]
    exact tauBit_step_mod4 _ _ _ (tauM_sub_antiParitySum_mod4 m X) (tauM_sub_antiParitySum_mod4 m Y)
  · rw [ite_eq_right hm, ite_eq_right hm, ite_eq_right hm]
    have hm0 : m = 0 := by omega
    subst hm0
    rfl

-- EvenClifford_08_GroupLawAndHigher.lean | Блок 3 (испр.): antiCarryBool .. end EvenClifford08GroupLawAndHigher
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

private theorem bool_and_emod_one (a b : Int) :
    ((a % 2 == 1) && (b % 2 == 1)) = true ↔ a % 2 = 1 ∧ b % 2 = 1 := by
  simp only [Bool.and_eq_true, beq_iff_eq]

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
    dsimp only [decodeBitSyndrome, isOddInt]
    by_cases hxy :
        X ⟨k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩ % 2 = 1 ∧
        Y ⟨k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩ % 2 = 1
    · rw [ite_eq_left ((bool_and_emod_one _ _).mpr hxy), ite_eq_left hxy]
    · rw [ite_eq_right (fun hb => hxy ((bool_and_emod_one _ _).mp hb)), ite_eq_right hxy]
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


