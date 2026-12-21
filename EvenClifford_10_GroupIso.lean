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

open EvenClifford01a EvenClifford05ExactQuotient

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
    · rw [ite_eq_left huv, ite_eq_left huv, ite_eq_left huv]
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
    · rw [ite_eq_right huv, ite_eq_right huv, ite_eq_right huv]; rfl
  · intro u v
    dsimp only [matrixToModel, syndromeToModel, decodeBitSyndrome, AbelianModel.add, matAdd]
    by_cases huv : u.val < v.val
    · rw [ite_eq_left huv, ite_eq_left huv, ite_eq_left huv]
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
    · rw [ite_eq_right huv, ite_eq_right huv, ite_eq_right huv]; rfl
  · intro u
    dsimp only [matrixToModel, syndromeToModel, decodeBitSyndrome, AbelianModel.add, matAdd]
    by_cases hu0 : u.val = 0
    · rw [ite_eq_left hu0, ite_eq_left hu0, ite_eq_left hu0]; rfl
    · rw [ite_eq_right hu0, ite_eq_right hu0, ite_eq_right hu0,
          EvenClifford08GroupLawAndHigher.isOddInt_add,
          EvenClifford08GroupLawAndHigher.isOddInt_add]
      generalize isOddInt (X ⟨u.val, by omega⟩ ⟨2 * m - 1 - u.val, by omega⟩) = xu
      generalize isOddInt (Y ⟨u.val, by omega⟩ ⟨2 * m - 1 - u.val, by omega⟩) = yu
      generalize isOddInt (X ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩) = x0
      generalize isOddInt (Y ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩) = y0
      cases xu <;> cases yu <;> cases x0 <;> cases y0 <;> rfl

/-- Tail antidiagonal parity sum `∑_{1 ≤ k < m} (X k (comp k) % 2)`. -/
def tailAntiParitySum (m : Nat) (X : Mat (2 * m)) : Int :=
  sumNat m (fun k =>
    if 1 ≤ k then
      X ⟨k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩ % 2
    else 0)

end EvenClifford10GroupIso

