import EvenClifford_08_GroupLawAndHigher
import EvenClifford_11a_TailCarry

/-!
# EvenClifford_10_GroupIso

Standalone Lean 4 (`Init` only, zero Mathlib, zero `sorry`, zero custom axioms)
additive group model and general tail-carry law for the quotient of
skew-symmetric integer matrices `Skew m` by `InGeneratedLattice m` (`2 ≤ m`):

    Fin 4 × (Fin (m * m - 1) → Bool)

representing `Z / 4Z × (Z / 2Z) ^ (m * m - 1)`.
-/

namespace EvenClifford10GroupIso

open EvenClifford08GroupLawAndHigher
open EvenClifford01a
open EvenClifford05ExactQuotient

/-- Addition modulo `4` on `Fin 4`. -/
def addFin4 (a b : Fin 4) : Fin 4 :=
  ⟨(a.val + b.val) % 4, Nat.mod_lt _ (by decide)⟩

/-- Negation modulo `4` on `Fin 4`. -/
def negFin4 (a : Fin 4) : Fin 4 :=
  ⟨(4 - a.val) % 4, Nat.mod_lt _ (by decide)⟩

theorem addFin4_zero_left (a : Fin 4) : addFin4 ⟨0, by decide⟩ a = a := by
  apply Fin.ext; dsimp only [addFin4]; omega

theorem addFin4_comm (a b : Fin 4) : addFin4 a b = addFin4 b a := by
  apply Fin.ext; dsimp only [addFin4]; omega

theorem addFin4_assoc (a b c : Fin 4) :
    addFin4 (addFin4 a b) c = addFin4 a (addFin4 b c) := by
  apply Fin.ext; dsimp only [addFin4]; omega

theorem addFin4_neg_left (a : Fin 4) :
    addFin4 (negFin4 a) a = ⟨0, by decide⟩ := by
  apply Fin.ext; dsimp only [addFin4, negFin4]; omega

/-- Direct product model of `Z / 4Z × (Z / 2Z) ^ (m * m - 1)`. -/
structure AbelianModel (m : Nat) where
  z4 : Fin 4
  z2PairUpper : Fin m → Fin m → Bool
  z2PairCross : Fin m → Fin m → Bool
  z2AntiDiff : Fin m → Bool

/-- Zero element of `AbelianModel m`. -/
def AbelianModel.zero (m : Nat) : AbelianModel m where
  z4 := ⟨0, by decide⟩
  z2PairUpper _ _ := false
  z2PairCross _ _ := false
  z2AntiDiff _ := false

/-- Componentwise group operation: `+ mod 4` on `z4` and `xor` on all `Z / 2Z` slots. -/
def AbelianModel.add {m : Nat} (x y : AbelianModel m) : AbelianModel m where
  z4 := addFin4 x.z4 y.z4
  z2PairUpper u v := xor (x.z2PairUpper u v) (y.z2PairUpper u v)
  z2PairCross u v := xor (x.z2PairCross u v) (y.z2PairCross u v)
  z2AntiDiff u := xor (x.z2AntiDiff u) (y.z2AntiDiff u)

/-- Canonical normalization predicate keeping unused slots fixed at `false`. -/
def IsCanonicalModel (m : Nat) (a : AbelianModel m) : Prop :=
  (∀ u v : Fin m, ¬ u.val < v.val → a.z2PairUpper u v = false) ∧
  (∀ u v : Fin m, ¬ u.val < v.val → a.z2PairCross u v = false) ∧
  (∀ u : Fin m, u.val = 0 → a.z2AntiDiff u = false)

theorem IsCanonicalModel.zero (m : Nat) : IsCanonicalModel m (AbelianModel.zero m) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem IsCanonicalModel.add {m : Nat} {x y : AbelianModel m}
    (hx : IsCanonicalModel m x) (hy : IsCanonicalModel m y) :
    IsCanonicalModel m (AbelianModel.add x y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v huv; dsimp only [AbelianModel.add]; rw [hx.1 u v huv, hy.1 u v huv]; rfl
  · intro u v huv; dsimp only [AbelianModel.add]; rw [hx.2.1 u v huv, hy.2.1 u v huv]; rfl
  · intro u hu; dsimp only [AbelianModel.add]; rw [hx.2.2 u hu, hy.2.2 u hu]; rfl

/-- Number of active `Z / 2Z` coordinates in `AbelianModel m`:
    `m * (m - 1) / 2 + m * (m - 1) / 2 + (m - 1) = m * m - 1` for `1 ≤ m`. -/
def z2SlotCount (m : Nat) : Nat :=
  m * (m - 1) / 2 + m * (m - 1) / 2 + (m - 1)

theorem z2SlotCount_eq_sq_sub_one (m : Nat) (hm : 1 ≤ m) :
    z2SlotCount m = m * m - 1 := by
  unfold z2SlotCount
  have heven : m * (m - 1) % 2 = 0 := by
    cases m with
    | zero => omega
    | succ k =>
      have hpar : (k + 1) % 2 = 0 ∨ k % 2 = 0 := by omega
      cases hpar with
      | inl h1 => rw [Nat.add_sub_cancel, Nat.mul_mod, h1]; omega
      | inr h2 => rw [Nat.add_sub_cancel, Nat.mul_mod, h2]; omega
  have hsq : m * (m - 1) + m = m * m := by
    cases m with
    | zero => omega
    | succ k => rw [Nat.add_sub_cancel, ← Nat.mul_succ]
  omega

/-- Convert a boolean bit into `0` or `1` in `Nat`. -/
def b2n (b : Bool) : Nat :=
  if b then 1 else 0

/-- Change of coordinates from `BitSyndrome m` (`1 ≤ m`) to `AbelianModel m`. -/
def syndromeToModel (m : Nat) (hm : 1 ≤ m) (b : BitSyndrome m) : AbelianModel m :=
  let a0 := b.antiBit ⟨0, by omega⟩
  { z4 := ⟨(b2n a0 + 2 * b2n b.tauBit) % 4, Nat.mod_lt _ (by decide)⟩
    z2PairUpper := fun u v => if u.val < v.val then b.pairUpper u v else false
    z2PairCross := fun u v => if u.val < v.val then b.pairCross u v else false
    z2AntiDiff := fun u => if u.val = 0 then false else xor (b.antiBit u) a0 }

/-- Explicit inverse change of coordinates from `AbelianModel m` (`1 ≤ m`)
    back to canonical `BitSyndrome m`. -/
def modelToSyndrome (m : Nat) (_hm : 1 ≤ m) (a : AbelianModel m) : BitSyndrome m :=
  let a0 : Bool := decide (a.z4.val % 2 = 1)
  let t0 : Bool := decide (2 ≤ a.z4.val)
  { pairUpper := fun u v => if u.val < v.val then a.z2PairUpper u v else false
    pairCross := fun u v => if u.val < v.val then a.z2PairCross u v else false
    antiBit := fun u => if u.val = 0 then a0 else xor (a.z2AntiDiff u) a0
    tauBit := t0 }

theorem syndromeToModel_isCanonical (m : Nat) (hm : 1 ≤ m) (b : BitSyndrome m) :
    IsCanonicalModel m (syndromeToModel m hm b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v hnot; dsimp only [syndromeToModel]; exact ite_eq_right hnot
  · intro u v hnot; dsimp only [syndromeToModel]; exact ite_eq_right hnot
  · intro u hu0; dsimp only [syndromeToModel]; exact ite_eq_left hu0

theorem modelToSyndrome_isCanonical (m : Nat) (hm : 1 ≤ m) (a : AbelianModel m) :
    IsCanonicalSyndrome m (modelToSyndrome m hm a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v hnot; dsimp only [modelToSyndrome]; exact ite_eq_right hnot
  · intro u v hnot; dsimp only [modelToSyndrome]; exact ite_eq_right hnot
  · intro hm0; omega


/-- Left inverse: `modelToSyndrome m hm (syndromeToModel m hm b) = canonicalizeSyndrome m b`. -/
theorem modelToSyndrome_syndromeToModel (m : Nat) (hm : 1 ≤ m) (b : BitSyndrome m) :
    modelToSyndrome m hm (syndromeToModel m hm b) = canonicalizeSyndrome m b := by
  have hbit0 : ∀ a0 tb : Bool, decide ((b2n a0 + 2 * b2n tb) % 4 % 2 = 1) = a0 := by
    intro a0 tb; cases a0 <;> cases tb <;> rfl
  have hbitU : ∀ au a0 tb : Bool, xor (xor au a0) (decide ((b2n a0 + 2 * b2n tb) % 4 % 2 = 1)) = au := by
    intro au a0 tb; cases au <;> cases a0 <;> cases tb <;> rfl
  have hbitT : ∀ a0 tb : Bool, decide (2 ≤ (b2n a0 + 2 * b2n tb) % 4) = tb := by
    intro a0 tb; cases a0 <;> cases tb <;> rfl
  cases b with
  | mk up cr an tb =>
    dsimp only [modelToSyndrome, syndromeToModel, canonicalizeSyndrome]
    by_cases hm0 : m = 0
    · omega
    · have hpos : 0 < m := by omega
      rw [ite_eq_left hpos]
      congr 1
      · funext u v
        by_cases huv : u.val < v.val
        · rw [ite_eq_left huv, ite_eq_left huv]
        · rw [ite_eq_right huv, ite_eq_right huv]
      · funext u v
        by_cases huv : u.val < v.val
        · rw [ite_eq_left huv, ite_eq_left huv]
        · rw [ite_eq_right huv, ite_eq_right huv]
      · funext u
        by_cases hu0 : u.val = 0
        · rw [ite_eq_left hu0]
          have hfin : u = ⟨0, by omega⟩ := Fin.ext hu0
          subst hfin
          exact hbit0 _ tb
        · rw [ite_eq_right hu0, ite_eq_right hu0]
          exact hbitU (an u) _ tb
      · exact hbitT _ tb

/-- Right inverse: `syndromeToModel m hm (modelToSyndrome m hm a) = a`
    on every canonical element `a : AbelianModel m`. -/
theorem syndromeToModel_modelToSyndrome (m : Nat) (hm : 1 ≤ m)
    {a : AbelianModel m} (ha : IsCanonicalModel m a) :
    syndromeToModel m hm (modelToSyndrome m hm a) = a := by
  cases ha with
  | intro hup hrest =>
    cases hrest with
    | intro hcr had =>
      cases a with
      | mk z4 up cr ad =>
        dsimp only at hup hcr had
        dsimp only [syndromeToModel, modelToSyndrome]
        congr 1
        · cases z4 with
          | mk v hv =>
            apply Fin.ext
            have hcases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
            cases hcases with
            | inl h0 => subst h0; simp [b2n]
            | inr h123 =>
              cases h123 with
              | inl h1 => subst h1; simp [b2n]
              | inr h23 =>
                cases h23 with
                | inl h2 => subst h2; simp [b2n]
                | inr h3 => subst h3; simp [b2n]
        · funext u v
          by_cases huv : u.val < v.val
          · simp only [huv, ite_true]
          · simp only [huv, ite_false, hup u v huv]
        · funext u v
          by_cases huv : u.val < v.val
          · simp only [huv, ite_true]
          · simp only [huv, ite_false, hcr u v huv]
        · funext u
          by_cases hu0 : u.val = 0
          · simp only [hu0, ite_true, had u hu0]
          · simp only [hu0, ite_false]
            cases z4 with
            | mk v hv =>
              have hcases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
              cases hcases with
              | inl h0 => subst h0; simp
              | inr h123 =>
                cases h123 with
                | inl h1 => subst h1; simp
                | inr h23 =>
                  cases h23 with
                  | inl h2 => subst h2; simp
                  | inr h3 => subst h3; simp

/-- Direct invariant encoding from a matrix `X : Mat (2 * m)` (`1 ≤ m`) into
    `AbelianModel m`, packing `(antiBit 0, tauBit)` into `z4 : Fin 4` via
    `syndromeToModel m hm (decodeBitSyndrome m X)`. -/
def matrixToModel (m : Nat) (hm : 1 ≤ m) (X : Mat (2 * m)) : AbelianModel m :=
  syndromeToModel m hm (decodeBitSyndrome m X)

theorem matrixToModel_isCanonical (m : Nat) (hm : 1 ≤ m) (X : Mat (2 * m)) :
    IsCanonicalModel m (matrixToModel m hm X) :=
  syndromeToModel_isCanonical m hm (decodeBitSyndrome m X)

/-- Injectivity of `syndromeToModel` on decoded syndromes already holds for `1 ≤ m`. -/
theorem matrixToModel_eq_iff_decode (m : Nat) (hm : 1 ≤ m) (X Y : Mat (2 * m)) :
    matrixToModel m hm X = matrixToModel m hm Y ↔
    decodeBitSyndrome m X = decodeBitSyndrome m Y := by
  constructor
  · intro hmod
    have h1 := congrArg (modelToSyndrome m hm) hmod
    unfold matrixToModel at h1
    rw [modelToSyndrome_syndromeToModel m hm,
        modelToSyndrome_syndromeToModel m hm,
        canonicalizeSyndrome_eq_self (decodeBitSyndrome_isCanonical m X),
        canonicalizeSyndrome_eq_self (decodeBitSyndrome_isCanonical m Y)] at h1
    exact h1
  · intro hdec
    unfold matrixToModel
    rw [hdec]

/-- `matrixToModel` depends only on the coset of `X` modulo `InGeneratedLattice m`
    for skew-symmetric `X, Y : Mat (2 * m)` (`2 ≤ m`). -/
theorem matrixToModel_eq_iff_coset (m : Nat) (hm : 2 ≤ m)
    (X Y : Mat (2 * m)) (hX : IsSkew X) (hY : IsSkew Y) :
    matrixToModel m (by omega) X = matrixToModel m (by omega) Y ↔
    InGeneratedLattice m (EvenClifford05ExactQuotient.matSub X Y) :=
  (matrixToModel_eq_iff_decode m (by omega) X Y).trans
    (decodeBitSyndrome_eq_iff_coset m hm X Y hX hY)

/-- Elementwise parity of `isOddInt` turns integer subtraction into boolean `xor`,
    reusing `EvenClifford08GroupLawAndHigher.isOddInt_add` without name shadowing. -/
theorem isOddInt_sub (x y : Int) :
    isOddInt (x - y) = xor (isOddInt x) (isOddInt y) := by
  have heq : x - y = x + (-y) := by omega
  rw [heq, EvenClifford08GroupLawAndHigher.isOddInt_add]
  have hneg : isOddInt (-y) = isOddInt y := by
    unfold isOddInt
    have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
    cases hy with
    | inl h0 =>
      have hn : (-y) % 2 = 0 := by omega
      rw [h0, hn]
    | inr h1 =>
      have hn : (-y) % 2 = 1 := by omega
      rw [h1, hn]
  rw [hneg]

/-- On the `z2PairUpper`, `z2PairCross`, and `z2AntiDiff` coordinates,
    `matrixToModel` is unconditionally additive under `matAdd`. -/
theorem matrixToModel_z2_add (m : Nat) (hm : 1 ≤ m) (X Y : Mat (2 * m)) :
    (∀ u v : Fin m,
      (matrixToModel m hm (matAdd X Y)).z2PairUpper u v =
      (AbelianModel.add (matrixToModel m hm X) (matrixToModel m hm Y)).z2PairUpper u v) ∧
    (∀ u v : Fin m,
      (matrixToModel m hm (matAdd X Y)).z2PairCross u v =
      (AbelianModel.add (matrixToModel m hm X) (matrixToModel m hm Y)).z2PairCross u v) ∧
    (∀ u : Fin m,
      (matrixToModel m hm (matAdd X Y)).z2AntiDiff u =
      (AbelianModel.add (matrixToModel m hm X) (matrixToModel m hm Y)).z2AntiDiff u) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    dsimp only [matrixToModel, syndromeToModel, decodeBitSyndrome, AbelianModel.add, matAdd]
    by_cases huv : u.val < v.val
    · simp only [huv, ite_true]
      have hrearr :
          (X ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ + Y ⟨u.val, by omega⟩ ⟨v.val, by omega⟩) -
          (X (comp ⟨u.val, by omega⟩) (comp ⟨v.val, by omega⟩) +
           Y (comp ⟨u.val, by omega⟩) (comp ⟨v.val, by omega⟩)) =
          (X ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ -
           X (comp ⟨u.val, by omega⟩) (comp ⟨v.val, by omega⟩)) +
          (Y ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ -
           Y (comp ⟨u.val, by omega⟩) (comp ⟨v.val, by omega⟩)) := by
        omega
      rw [hrearr, EvenClifford08GroupLawAndHigher.isOddInt_add]
    · simp only [huv, ite_false]; rfl
  · intro u v
    dsimp only [matrixToModel, syndromeToModel, decodeBitSyndrome, AbelianModel.add, matAdd]
    by_cases huv : u.val < v.val
    · simp only [huv, ite_true]
      have hrearr :
          (X ⟨u.val, by omega⟩ (comp ⟨v.val, by omega⟩) +
           Y ⟨u.val, by omega⟩ (comp ⟨v.val, by omega⟩)) -
          (X (comp ⟨u.val, by omega⟩) ⟨v.val, by omega⟩ +
           Y (comp ⟨u.val, by omega⟩) ⟨v.val, by omega⟩) =
          (X ⟨u.val, by omega⟩ (comp ⟨v.val, by omega⟩) -
           X (comp ⟨u.val, by omega⟩) ⟨v.val, by omega⟩) +
          (Y ⟨u.val, by omega⟩ (comp ⟨v.val, by omega⟩) -
           Y (comp ⟨u.val, by omega⟩) ⟨v.val, by omega⟩) := by
        omega
      rw [hrearr, EvenClifford08GroupLawAndHigher.isOddInt_add]
    · simp only [huv, ite_false]; rfl
  · intro u
    dsimp only [matrixToModel, syndromeToModel, decodeBitSyndrome, AbelianModel.add, matAdd]
    by_cases hu0 : u.val = 0
    · simp only [hu0, ite_true]; rfl
    · simp only [hu0, ite_false,
                 EvenClifford08GroupLawAndHigher.isOddInt_add]
    
      generalize isOddInt (X ⟨u.val, by omega⟩ ⟨2 * m - 1 - u.val, by omega⟩) = xu
      generalize isOddInt (Y ⟨u.val, by omega⟩ ⟨2 * m - 1 - u.val, by omega⟩) = yu
      generalize isOddInt (X ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩) = x0
      generalize isOddInt (Y ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩) = y0
      cases xu <;> cases yu <;> cases x0 <;> cases y0 <;> rfl

/-- Tail antidiagonal parity sum `∑_{1 ≤ k < m} (X k (comp k) % 2)`. -/
def tailAntiParitySum (m : Nat) (X : Mat (2 * m)) : Int :=
  sumNat m (fun k =>
    if _hk : 1 ≤ k ∧ k < m then
      X ⟨k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩ % 2
    else 0)

section TailCarryBridge

open EvenClifford11a
open EvenClifford11a.EvenClifford11b
open EvenClifford11a.EvenClifford11c

/-- Bridge identifying `tailAntiParitySum m X` with `tailParitySum (antiEntry m X) 1 (m - 1)`,
    proved by a single induction using `tailParitySum_append` from `EvenClifford11c`. -/
theorem tailAntiParitySum_eq_window (m : Nat) (X : Mat (2 * m)) :
    tailAntiParitySum m X = Int.ofNat (tailParitySum (antiEntry m X) 1 (m - 1)) := by
  have hof : ∀ x y : Nat, Int.ofNat (x + y) = Int.ofNat x + Int.ofNat y := by
    intro x y
    exact Int.natCast_add x y
  cases m with
  | zero => rfl
  | succ k =>
    have hstep : ∀ r : Nat, r ≤ k →
        sumNat (r + 1) (fun i =>
          if _hi : 1 ≤ i ∧ i < k + 1 then
            antiEntry (k + 1) X i % 2
          else 0) =
        Int.ofNat (tailParitySum (antiEntry (k + 1) X) 1 r) := by
      intro r hr
      induction r with
      | zero =>
        change (0 + if _hi : 1 ≤ 0 ∧ 0 < k + 1 then antiEntry (k + 1) X 0 % 2 else 0) =
          Int.ofNat (tailParitySum (antiEntry (k + 1) X) 1 0)
        rw [dite_eq_right (by omega)]
        simp [tailParitySum]
      | succ n ih =>
        have hprev := ih (by omega)
        have hcond : 1 ≤ n + 1 ∧ n + 1 < k + 1 := by omega
        have happ :
            tailParitySum (antiEntry (k + 1) X) 1 (n + 1) =
              tailParitySum (antiEntry (k + 1) X) 1 n +
              tailParitySum (antiEntry (k + 1) X) (1 + n) 1 :=
          tailParitySum_append (antiEntry (k + 1) X) 1 n 1
        have hidx : 1 + n = n + 1 := by omega
        have hunit :
            Int.ofNat (tailParitySum (antiEntry (k + 1) X) (1 + n) 1) =
              antiEntry (k + 1) X (n + 1) % 2 := by
          rw [hidx]
          simp [tailParitySum, parityNat]
          exact Int.natAbs_of_nonneg (Int.emod_nonneg _ (by omega))
        change sumNat (n + 1) (fun i =>
            if _hi : 1 ≤ i ∧ i < k + 1 then
              antiEntry (k + 1) X i % 2
            else 0) +
          (if _hi : 1 ≤ n + 1 ∧ n + 1 < k + 1 then
            antiEntry (k + 1) X (n + 1) % 2
          else 0) =
          Int.ofNat (tailParitySum (antiEntry (k + 1) X) 1 (n + 1))
        rw [hprev, dite_eq_left hcond, happ, hof, hunit]
    have hfull := hstep k (Nat.le_refl k)
    rw [Nat.add_sub_cancel, ← hfull]
    unfold tailAntiParitySum
    apply sumNat_congr
    intro i _hi
    by_cases hcond : 1 ≤ i ∧ i < k + 1
    · rw [dite_eq_left hcond, dite_eq_left hcond]
      unfold antiEntry
      rw [dite_eq_left hcond.2]
    · rw [dite_eq_right hcond, dite_eq_right hcond]

def z4Invariant (m : Nat) (X : Mat (2 * m)) : Fin 4 :=
  ⟨((tauM m X - tailAntiParitySum m X) % 4).toNat, by
    have hge : 0 ≤ (tauM m X - tailAntiParitySum m X) % 4 :=
      Int.emod_nonneg _ (by omega)
    have hlt : (tauM m X - tailAntiParitySum m X) % 4 < 4 :=
      Int.emod_lt_of_pos _ (by omega)
    omega⟩

theorem z4Invariant_zero (m : Nat) :
    z4Invariant m (fun _ _ => 0) = ⟨0, by decide⟩ := by
  have hsum_zero : ∀ (f : Nat → Int), (∀ u, f u = 0) → ∀ r : Nat, sumNat r f = 0 := by
    intro f hf r
    induction r with
    | zero => rfl
    | succ n ih =>
      change sumNat n f + f n = 0
      rw [ih, hf n]
      omega
  have htau : tauM m (fun _ _ => 0) = 0 := by
    unfold tauM
    apply hsum_zero
    intro u
    simp

  have htail : tailAntiParitySum m (fun _ _ => 0) = 0 := by
    rw [tailAntiParitySum_eq_window]
    have hfun : antiEntry m (fun _ _ => 0) = fun _ => 0 := by
      funext k
      unfold antiEntry
      split <;> rfl
    rw [hfun, tailParitySum_zero]
    simp
  apply Fin.ext
  dsimp only [z4Invariant]
  rw [htau, htail]
  simp

end TailCarryBridge

/-- Explicit tail carry in `Fin 4` from adding `X` and `Y` on `1 ≤ k < m`,
    defined directly from `tailAntiParitySum` without extra external names. -/
def tailAntiCarry (m : Nat) (X Y : Mat (2 * m)) : Fin 4 :=
  ⟨((tailAntiParitySum m X + tailAntiParitySum m Y -
      tailAntiParitySum m (matAdd X Y)) % 4).toNat, by
    have hge : 0 ≤ (tailAntiParitySum m X + tailAntiParitySum m Y -
        tailAntiParitySum m (matAdd X Y)) % 4 :=
      Int.emod_nonneg _ (by omega)
    have hlt : (tailAntiParitySum m X + tailAntiParitySum m Y -
        tailAntiParitySum m (matAdd X Y)) % 4 < 4 :=
      Int.emod_lt_of_pos _ (by omega)
    omega⟩

/-- General addition law for `z4Invariant m` with no even-tail assumption. -/
theorem z4Invariant_matAdd_general (m : Nat) (X Y : Mat (2 * m)) :
    z4Invariant m (matAdd X Y) =
      addFin4 (addFin4 (z4Invariant m X) (z4Invariant m Y)) (tailAntiCarry m X Y) := by
  have htau := tauM_add m X Y
  let sX : Int := tauM m X - tailAntiParitySum m X
  let sY : Int := tauM m Y - tailAntiParitySum m Y
  let sXY : Int := tauM m (matAdd X Y) - tailAntiParitySum m (matAdd X Y)
  let d : Int := tailAntiParitySum m X + tailAntiParitySum m Y -
    tailAntiParitySum m (matAdd X Y)
  have hsum : sXY = sX + sY + d := by
    change tauM m (matAdd X Y) - tailAntiParitySum m (matAdd X Y) =
      (tauM m X - tailAntiParitySum m X) +
      (tauM m Y - tailAntiParitySum m Y) +
      (tailAntiParitySum m X + tailAntiParitySum m Y -
        tailAntiParitySum m (matAdd X Y))
    omega
  have hrX : ((sX % 4).toNat : Int) = sX % 4 :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hrY : ((sY % 4).toNat : Int) = sY % 4 :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hrXY : ((sXY % 4).toNat : Int) = sXY % 4 :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hd : ((d % 4).toNat : Int) = d % 4 :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  apply Fin.ext
  change (sXY % 4).toNat = (((sX % 4).toNat + (sY % 4).toNat) % 4 + (d % 4).toNat) % 4
  omega

/-- Specialization when `X` has even tail: every tail term of `matAdd X Y`
    has the same parity mod 2 as `Y`, so `tailAntiCarry m X Y = 0`. -/
theorem z4Invariant_matAdd_of_tail_even (m : Nat) (X Y : Mat (2 * m))
    (hX : ∀ (k : Nat) (_hk1 : 1 ≤ k) (hkm : k < m),
      X ⟨k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩ % 2 = 0)
    (_hY : ∀ (k : Nat) (_hk1 : 1 ≤ k) (hkm : k < m),
      Y ⟨k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩ % 2 = 0) :
    z4Invariant m (matAdd X Y) = addFin4 (z4Invariant m X) (z4Invariant m Y) := by
  have htailX : tailAntiParitySum m X = 0 := by
    unfold tailAntiParitySum
    have hz : ∀ r : Nat, r ≤ m →
        sumNat r (fun k =>
          if _hk : 1 ≤ k ∧ k < m then
            X ⟨k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩ % 2
          else 0) = 0 := by
      intro r hr
      induction r with
      | zero => rfl
      | succ n ih =>
        change sumNat n (fun k =>
            if _hk : 1 ≤ k ∧ k < m then
              X ⟨k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩ % 2
            else 0) +
          (if _hk : 1 ≤ n ∧ n < m then
            X ⟨n, by omega⟩ ⟨2 * m - 1 - n, by omega⟩ % 2
          else 0) = 0
        rw [ih (by omega)]
        by_cases hcond : 1 ≤ n ∧ n < m
        · rw [dite_eq_left hcond, hX n hcond.1 hcond.2]
          omega
        · rw [dite_eq_right hcond]
          omega
    exact hz m (Nat.le_refl m)
  have htailXY : tailAntiParitySum m (matAdd X Y) = tailAntiParitySum m Y := by
    unfold tailAntiParitySum
    apply sumNat_congr
    intro k _hk
    by_cases hcond : 1 ≤ k ∧ k < m
    · rw [dite_eq_left hcond, dite_eq_left hcond]
      dsimp only [matAdd]
      have hx0 := hX k hcond.1 hcond.2
      omega
    · rw [dite_eq_right hcond, dite_eq_right hcond]
  rw [z4Invariant_matAdd_general m X Y]
  have hc0 : (tailAntiCarry m X Y).val = 0 := by
    dsimp only [tailAntiCarry]
    rw [htailX, htailXY]
    simp
  apply Fin.ext
  have hlt : (addFin4 (z4Invariant m X) (z4Invariant m Y)).val < 4 :=
    (addFin4 (z4Invariant m X) (z4Invariant m Y)).isLt
  dsimp only [addFin4]
  rw [hc0]
  omega


/-- Combined structural summary for `2 ≤ m` (including `m = 7`, `Cl(4, 0)` in `so(14)`).
    Note: `matrixToModel` encodes the coset and `ℤ/2ℤ` slots, while `z4Invariant`
    carries the `ℤ/4ℤ` coordinate with explicit tail-parity defect `tailAntiCarry`. -/
theorem group_model_certificate (m : Nat) (hm : 2 ≤ m) :
    z2SlotCount m = m * m - 1 ∧
    (∀ b : BitSyndrome m,
      modelToSyndrome m (by omega) (syndromeToModel m (by omega) b) =
        canonicalizeSyndrome m b) ∧
    (∀ a : AbelianModel m, IsCanonicalModel m a →
      syndromeToModel m (by omega) (modelToSyndrome m (by omega) a) = a) ∧
    (∀ X Y : Mat (2 * m), IsSkew X → IsSkew Y →
      (matrixToModel m (by omega) X = matrixToModel m (by omega) Y ↔
        InGeneratedLattice m (EvenClifford05ExactQuotient.matSub X Y))) ∧
    (∀ X Y : Mat (2 * m),
      (∀ u v : Fin m,
        (matrixToModel m (by omega) (matAdd X Y)).z2PairUpper u v =
        (AbelianModel.add (matrixToModel m (by omega) X)
                          (matrixToModel m (by omega) Y)).z2PairUpper u v) ∧
      (∀ u v : Fin m,
        (matrixToModel m (by omega) (matAdd X Y)).z2PairCross u v =
        (AbelianModel.add (matrixToModel m (by omega) X)
                          (matrixToModel m (by omega) Y)).z2PairCross u v) ∧
      (∀ u : Fin m,
        (matrixToModel m (by omega) (matAdd X Y)).z2AntiDiff u =
        (AbelianModel.add (matrixToModel m (by omega) X)
                          (matrixToModel m (by omega) Y)).z2AntiDiff u)) ∧
    z4Invariant m (fun _ _ => 0) = ⟨0, by decide⟩ ∧
    (∀ X Y : Mat (2 * m),
      z4Invariant m (matAdd X Y) =
        addFin4 (addFin4 (z4Invariant m X) (z4Invariant m Y)) (tailAntiCarry m X Y)) ∧
    (∀ X Y : Mat (2 * m),
      (∀ (k : Nat) (_hk1 : 1 ≤ k) (hkm : k < m),
        X ⟨k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩ % 2 = 0) →
      (∀ (k : Nat) (_hk1 : 1 ≤ k) (hkm : k < m),
        Y ⟨k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩ % 2 = 0) →
      z4Invariant m (matAdd X Y) = addFin4 (z4Invariant m X) (z4Invariant m Y)) :=
  ⟨z2SlotCount_eq_sq_sub_one m (by omega),
   modelToSyndrome_syndromeToModel m (by omega),
   fun _ ha => syndromeToModel_modelToSyndrome m (by omega) ha,
   matrixToModel_eq_iff_coset m hm,
   matrixToModel_z2_add m (by omega),
   z4Invariant_zero m,
   z4Invariant_matAdd_general m,
   z4Invariant_matAdd_of_tail_even m⟩

theorem cl40_elementary_divisors_summary :
    z2SlotCount 7 = 48 ∧ 4 * 2 ^ 48 = 2 ^ 50 := by
  constructor
  · decide
  · have h4 : (4 : Nat) = 2 ^ 2 := by decide
    rw [h4, ← Nat.pow_add]

end EvenClifford10GroupIso

#print axioms EvenClifford10GroupIso.z2SlotCount_eq_sq_sub_one
#print axioms EvenClifford10GroupIso.modelToSyndrome_syndromeToModel
#print axioms EvenClifford10GroupIso.syndromeToModel_modelToSyndrome
#print axioms EvenClifford10GroupIso.matrixToModel_eq_iff_coset
#print axioms EvenClifford10GroupIso.matrixToModel_z2_add
#print axioms EvenClifford10GroupIso.z4Invariant_zero
#print axioms EvenClifford10GroupIso.z4Invariant_matAdd_general
#print axioms EvenClifford10GroupIso.z4Invariant_matAdd_of_tail_even
#print axioms EvenClifford10GroupIso.group_model_certificate
#print axioms EvenClifford10GroupIso.cl40_elementary_divisors_summary

