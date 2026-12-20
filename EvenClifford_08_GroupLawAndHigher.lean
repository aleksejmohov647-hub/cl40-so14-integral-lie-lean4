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
-- EvenClifford_08_GroupLawAndHigher.lean | Восстановление блока 2 (часть 1/2): antiCarry .. tauBit_step_mod4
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

-- EvenClifford_08_GroupLawAndHigher.lean | Блок 4 (испр.): zeroSyndrome .. end EvenClifford08GroupLawAndHigher
def zeroSyndrome (m : Nat) : BitSyndrome m where
  pairUpper _ _ := false
  pairCross _ _ := false
  antiBit _ := false
  tauBit := false

def unitAnti0 (m : Nat) : BitSyndrome m where
  pairUpper _ _ := false
  pairCross _ _ := false
  antiBit u := u.val == 0
  tauBit := false

theorem antiCarryBool_unitAnti0_self {m : Nat} (hm : 1 ≤ m) :
    antiCarryBool m (unitAnti0 m).antiBit (unitAnti0 m).antiBit = true := by
  unfold antiCarryBool unitAnti0
  dsimp only
  have hsingle :
      sumNat m (fun k =>
        if hk : k < m then
          if ((k == 0) && (k == 0)) then (1 : Int) else 0
        else 0) = 1 := by
    rw [sumNat_single m 0 _ (by omega)]
    · rw [dite_eq_left (by omega)]
      rfl
    · intro k hk hk0
      rw [dite_eq_left hk]
      have hbeq : (k == 0) = false := beq_eq_false_iff_ne.mpr hk0
      rw [hbeq]
      rfl
  rw [hsingle]
  rfl
 
-- EvenClifford_08_GroupLawAndHigher.lean | фикс строк 266 и 279: unitAnti0_order_four
theorem unitAnti0_order_four {m : Nat} (hm : 1 ≤ m) :
    let b1 := unitAnti0 m
    let b2 := syndromeAdd m b1 b1
    let b4 := syndromeAdd m b2 b2
    b2 ≠ zeroSyndrome m ∧ b4 = zeroSyndrome m := by
  dsimp only
  have hc := antiCarryBool_unitAnti0_self hm
  constructor
  · intro heq
    have ht := congrArg BitSyndrome.tauBit heq
    dsimp only [syndromeAdd, zeroSyndrome] at ht
    rw [hc] at ht
    dsimp only [unitAnti0] at ht
    cases ht
  · have ha2 : (syndromeAdd m (unitAnti0 m) (unitAnti0 m)).antiBit = fun _ => false := by
      funext u
      dsimp only [syndromeAdd, unitAnti0]
      cases (u.val == 0) <;> rfl
    have hc2 : antiCarryBool m (fun _ => false) (fun _ => false) = false := by
      unfold antiCarryBool
      have hcongr :
          sumNat m (fun k =>
            if hk : k < m then
              if (fun _ : Fin m => false) ⟨k, hk⟩ && (fun _ : Fin m => false) ⟨k, hk⟩
              then (1 : Int) else 0
            else 0) =
          sumNat m (fun _ => (0 : Int)) := by
        apply sumNat_congr
        intro k hk
        rw [dite_eq_left hk]
        rfl
      have hz : ∀ r, sumNat r (fun _ => (0 : Int)) = 0 := by
        intro r
        induction r with
        | zero => rfl
        | succ n ih => simp only [sumNat]; rw [ih]; rfl
      rw [hcongr, hz m]
      rfl
    cases hb2 : syndromeAdd m (unitAnti0 m) (unitAnti0 m) with
    | mk u2 c2 a2 t2 =>
      have ha_eq : a2 = fun _ => false := by
        have := congrArg BitSyndrome.antiBit hb2
        rw [ha2] at this
        exact this.symm
      have hu4 : (fun u v => xor (u2 u v) (u2 u v)) = fun _ _ => false := by
        funext u v
        cases u2 u v <;> rfl
      have hc4 : (fun u v => xor (c2 u v) (c2 u v)) = fun _ _ => false := by
        funext u v
        cases c2 u v <;> rfl
      have ht4 : xor (xor t2 t2) false = false := by
        cases t2 <;> rfl
      dsimp only [syndromeAdd, zeroSyndrome]
      rw [ha_eq, hc2, hu4, hc4, ht4]
      rfl

#print axioms unitAnti0_order_four
-- EvenClifford_08_GroupLawAndHigher.lean | Блок 5: halfDimEven .. end EvenClifford08GroupLawAndHigher
def halfDimEven (n : Nat) : Nat := 2 ^ (n - 1) - 1

theorem two_mul_halfDimEven {n : Nat} (hn : 1 ≤ n) :
    2 * halfDimEven n = 2 ^ n - 2 := by
  unfold halfDimEven
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ k =>
      rw [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm]
  have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
  omega

def popcountBelow : Nat → Nat → Nat
  | _, 0 => 0
  | mask, k + 1 => popcountBelow mask k + (if mask.testBit k then 1 else 0)

def clSignGen (n a b : Nat) : Int :=
  let swaps := sumNat n (fun j =>
    if b.testBit j then Int.ofNat (popcountBelow (a >>> (j + 1)) n) else 0)
  if swaps % 2 == 0 then 1 else -1

def phaseGen (n mc : Nat) : Int :=
  if popcountBelow mc n % 2 == 1 then 1 else -1

def compGenA (n j : Nat) : Mat (2 * halfDimEven n) := fun r c =>
  let bc := c.val + 1
  let br := r.val + 1
  let bj := 1 <<< j
  if (bj ^^^ bc) == br then phaseGen n bc * clSignGen n bj bc else 0

def compGenB (n j : Nat) : Mat (2 * halfDimEven n) := fun r c =>
  let bc := c.val + 1
  let br := r.val + 1
  let bj := 1 <<< j
  if (bc ^^^ bj) == br then phaseGen n bc * clSignGen n bc bj else 0

theorem halfDimEven_ge_two {n : Nat} (hn : 4 ≤ n) :
    2 ≤ halfDimEven n := by
  unfold halfDimEven
  have h8 : 8 ≤ 2 ^ (n - 1) := by
    calc
      8 = 2 ^ 3 := rfl
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

#print axioms two_mul_halfDimEven
#print axioms halfDimEven_ge_two
-- EvenClifford_08_GroupLawAndHigher.lean | Блок 6 (испр., 56 строк): higher_even_four_skew .. end EvenClifford08GroupLawAndHigher
theorem higher_even_four_skew {n : Nat} (hn : 4 ≤ n)
    (X : Mat (2 * halfDimEven n)) (hSkew : IsSkew X) :
    InGeneratedLattice (halfDimEven n) (matSmul 4 X) :=
  four_skew_in_generated (halfDimEven n) (halfDimEven_ge_two hn) X hSkew

-- EvenClifford_08_GroupLawAndHigher.lean | фикс строки 375: tau_pair_first_gen
private theorem tau_pair_first_gen {m : Nat} {x : Fin (2 * m)} (hx : x.val < m) :
    tauM m (F x (comp x)) = 1 := by
  have hne : x ≠ comp x := (comp_ne_self (by omega : (2 * m) % 2 = 0) x).symm
  unfold tauM
  rw [sumNat_single m x.val _ hx]
  · rw [dite_eq_left x.isLt]
    have hx1 : (⟨x.val, x.isLt⟩ : Fin (2 * m)) = x := Fin.ext rfl
    have hx2 : (⟨2 * m - 1 - x.val, by omega⟩ : Fin (2 * m)) = comp x := rfl
    rw [hx1, hx2]
    unfold F
    rw [fin_bne_true hne, fin_beq_true (rfl : x = x),
        fin_beq_true (rfl : comp x = comp x), fin_beq_false hne.symm]
    rfl
  · intro j hj hjx
    have hj2 : j < 2 * m := by omega
    rw [dite_eq_left hj2]
    have ne1 : x ≠ ⟨j, hj2⟩ := fun e => hjx (congrArg Fin.val e).symm
    have ne2 : comp x ≠ ⟨j, hj2⟩ := fun e => by
      have hv : (comp x).val = j := congrArg Fin.val e
      dsimp only [comp] at hv; omega
    unfold F
    rw [fin_beq_false ne1, fin_beq_false ne2, bool_and_false]
    rfl


theorem higher_even_pair_threshold {n : Nat} (hn : 4 ≤ n)
    (x y : Fin (2 * halfDimEven n)) (hxy : x ≠ y) (d : Int) :
    InGeneratedLattice (halfDimEven n) (matSmul d (F x y)) ↔
      (if y = comp x then (4 : Int) else 2) ∣ d := by
  have hm : 2 ≤ halfDimEven n := halfDimEven_ge_two hn
  by_cases hc : y = comp x
  · subst y; rw [ite_eq_left rfl]; constructor
    · intro h
      have ht := tauMod4M_of_inLatticeInv _ _ (inGeneratedLattice_subset_inv _ h)
      unfold TauMod4M at ht; rw [tauM_smul] at ht
      by_cases hx : x.val < halfDimEven n
      · rw [tau_pair_first_gen hx] at ht; omega
      · have hcx : (comp x).val < halfDimEven n := by dsimp only [comp]; omega
        have hfl : F x (comp x) = matSmul (-1) (F (comp x) (comp (comp x))) := by
          rw [comp_comp]; funext i j
          rw [matSmul, Int.neg_mul, Int.one_mul, F_antisymm (comp x) x i j]
        rw [hfl, tauM_smul, tau_pair_first_gen hcx] at ht; omega
    · rintro ⟨k, rfl⟩
      have heq : matSmul (4 * k) (F x (comp x)) = matSmul k (matSmul 4 (K x)) := by
        funext i j; simp only [matSmul, K, Int.mul_comm 4 k, Int.mul_assoc]
      rw [heq]; exact InGeneratedLattice.smul k (four_Kx_in_generated_lattice _ hm x)
  · rw [ite_eq_right hc]; constructor
    · intro h
      rcases inGeneratedLattice_subset_inv _ h with ⟨P, M, add, _, _, hp, hm', _, _⟩
      have a := add x y; have b := add (comp x) (comp y)
      have e : F x y x y = 1 := by
        unfold F; rw [fin_bne_true hxy, fin_beq_true rfl, fin_beq_true rfl, fin_beq_false hxy.symm]; rfl
      have ec : F x y (comp x) (comp y) = 0 := by
        have h0 := (comp_ne_self (by omega : (2 * halfDimEven n) % 2 = 0) x).symm
        unfold F; rw [fin_beq_false h0, fin_beq_false hc, bool_and_false]; rfl
      rw [matSmul, e, Int.mul_one] at a; rw [matSmul, ec, Int.mul_zero, hp x y, hm' x y] at b; omega
    · rintro ⟨k, rfl⟩
      have heq : matSmul (2 * k) (F x y) = matSmul k (matSmul 2 (F x y)) := by
        funext i j; simp only [matSmul, Int.mul_comm 2 k, Int.mul_assoc]
      rw [heq]; exact InGeneratedLattice.smul k (two_F_in_generated_lattice _ x y hc)

#print axioms higher_even_four_skew
#print axioms higher_even_pair_threshold
-- EvenClifford_08_GroupLawAndHigher.lean | Блок 7 (испр.): antiEntry .. end EvenClifford08GroupLawAndHigher
def antiEntry (m : Nat) (X : Mat (2 * m)) (k : Nat) : Int :=
  if hk : k < m then X ⟨k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩ else 0

def phiZ4 (m : Nat) (X : Mat (2 * m)) : Int :=
  (tauM m X - antiParitySum m X + antiEntry m X 0 % 2) % 4

theorem antiEntry_add (m : Nat) (X Y : Mat (2 * m)) (k : Nat) :
    antiEntry m (matAdd X Y) k = antiEntry m X k + antiEntry m Y k := by
  unfold antiEntry matAdd
  by_cases hk : k < m
  · rw [dite_eq_left hk, dite_eq_left hk, dite_eq_left hk]
  · rw [dite_eq_right hk, dite_eq_right hk, dite_eq_right hk]; omega

/-- Проекция на прямой множитель `ℤ / 4ℤ` — строгий аддитивный гомоморфизм
    при чётности антидиагональных координат хвоста `k ≥ 1` (достаточно условия на `X`;
    аргумент `_hY` сохранён для совместимости сигнатуры). Прибавление `antiEntry m X 0 % 2`
    компенсирует нулевое слагаемое в `-antiParitySum m X`, и поточечно совпадает
    с `(tauM m X - antiParitySum m X + (antiEntry m X 0)^2) % 4`,
    так как `a^2 ≡ a % 2 (mod 4)` для любого `a : Int`. -/
theorem phiZ4_add_of_tail_even (m : Nat) (X Y : Mat (2 * m))
    (hX : ∀ k, 1 ≤ k → k < m → antiEntry m X k % 2 = 0)
    (_hY : ∀ k, 1 ≤ k → k < m → antiEntry m Y k % 2 = 0) :
    phiZ4 m (matAdd X Y) = (phiZ4 m X + phiZ4 m Y) % 4 := by
  unfold phiZ4
  have hcarry :
      antiCarry m X Y =
        if antiEntry m X 0 % 2 = 1 ∧ antiEntry m Y 0 % 2 = 1 then 1 else 0 := by
    by_cases hm : 0 < m
    · unfold antiCarry
      rw [sumNat_single m 0 _ hm]
      · unfold antiEntry
        rw [dite_eq_left hm, dite_eq_left hm, dite_eq_left hm]
      · intro k hk hk0
        rw [dite_eq_left hk]
        have hx0 : X ⟨k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩ % 2 = 0 := by
          have h := hX k (by omega) hk
          unfold antiEntry at h; rw [dite_eq_left hk] at h; exact h
        rw [ite_eq_right (fun h => by omega)]
    · unfold antiCarry
      have hm0 : m = 0 := by omega
      subst hm0
      have hx0 : antiEntry 0 X 0 = 0 := by
        unfold antiEntry
        rw [dite_eq_right (by omega)]
      rw [hx0, ite_eq_right (fun h => by omega)]
      rfl
  have htau := tauM_add m X Y
  have hap := antiParitySum_add_carry m X Y
  have ha0 := antiEntry_add m X Y 0
  rw [hcarry] at hap
  by_cases h0 : antiEntry m X 0 % 2 = 1 ∧ antiEntry m Y 0 % 2 = 1
  · rw [ite_eq_left h0] at hap
    omega
  · rw [ite_eq_right h0] at hap
    omega

#print axioms phiZ4_add_of_tail_even
end EvenClifford08GroupLawAndHigher
