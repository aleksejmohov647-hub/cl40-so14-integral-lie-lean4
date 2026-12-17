import EvenClifford_07_ExactIndex
import Cl40_PairedBridge

/-!
# Index of the compressed integral Cl(4,0) Lie lattice

Ambient space: all 14 × 14 skew-symmetric integer matrices.
Lattice: the integer Lie span of A0,...,A3,B0,...,B3 of module 11.
The proof first reduces all eight matrices to the five-generator model,
then uses Bridge14.compressed_iff_paired at m = 7. The result is a
bijection of the actual additive quotient with Fin (2 ^ 50).
-/

namespace Cl40ExactIndex

open IntegralLatticeCl40
open EvenClifford07ExactIndex

/-- Integer Lie span with all eight compressed matrices as the only generators. -/
inductive InLieSpan8 : Mat14 → Prop where
  | genA0 : InLieSpan8 A0
  | genA1 : InLieSpan8 A1
  | genA2 : InLieSpan8 A2
  | genA3 : InLieSpan8 A3
  | genB0 : InLieSpan8 B0
  | genB1 : InLieSpan8 B1
  | genB2 : InLieSpan8 B2
  | genB3 : InLieSpan8 B3
  | add {X Y} : InLieSpan8 X → InLieSpan8 Y → InLieSpan8 (matAdd X Y)
  | sub {X Y} : InLieSpan8 X → InLieSpan8 Y → InLieSpan8 (matSub X Y)
  | smul (c : Int) {X} : InLieSpan8 X → InLieSpan8 (matSmul c X)
  | comm {X Y} : InLieSpan8 X → InLieSpan8 Y → InLieSpan8 (matComm X Y)

theorem eight_iff_five (X : Mat14) : InLieSpan8 X ↔ InLieSpan5 X := by
  constructor
  · intro h
    induction h with
    | genA0 => exact .genA0
    | genA1 => exact .genA1
    | genA2 => exact .genA2
    | genA3 => exact .genA3
    | genB0 => exact .genB0
    | genB1 => exact B1_in_L5
    | genB2 => exact B2_in_L5
    | genB3 => exact B3_in_L5
    | add _ _ p q => exact .add p q
    | sub _ _ p q => exact .sub p q
    | smul c _ p => exact .smul c p
    | comm _ _ p q => exact .comm p q
  · intro h
    induction h with
    | genA0 => exact .genA0
    | genA1 => exact .genA1
    | genA2 => exact .genA2
    | genA3 => exact .genA3
    | genB0 => exact .genB0
    | add _ _ p q => exact .add p q
    | sub _ _ p q => exact .sub p q
    | smul c _ p => exact .smul c p
    | comm _ _ p q => exact .comm p q
    | congr h _ p => exact (funext fun i => funext (h i)) ▸ p

theorem eight_iff_paired (X : Mat14) :
    InLieSpan8 X ↔ EvenClifford01a.InGeneratedLattice 7 X :=
  (eight_iff_five X).trans (Bridge14.compressed_iff_paired X)

theorem span_is_skew {X : Mat14} (h : InLieSpan8 X) : EvenClifford01a.IsSkew X := by
  have inv := (EvenClifford05ExactQuotient.inGeneratedLattice_iff_inLatticeInv
    7 (by decide) X).mp ((eight_iff_paired X).mp h)
  exact (EvenClifford05ExactQuotient.latticeInv_coords 7 X inv).1

abbrev Skew14 := Skew 7

def classNumber (X : Skew14) : Fin (2 ^ 50) := rank 7 (by decide) X

def representative (i : Fin (2 ^ 50)) : Skew14 := unrank 7 i

theorem same_number_iff (X Y : Skew14) :
    classNumber X = classNumber Y ↔ InLieSpan8 (matSub X.val Y.val) :=
  (rank_eq_iff 7 (by decide) X Y).trans (eight_iff_paired (matSub X.val Y.val)).symm

theorem number_representative (i : Fin (2 ^ 50)) :
    classNumber (representative i) = i :=
  rank_unrank 7 (by decide) i

/-- X and Y are equivalent precisely when X − Y belongs to the eight-generator span. -/
def compressedSetoid : Setoid Skew14 :=
  setoidVia (fun X Y : Skew14 => InLieSpan8 (matSub X.val Y.val))
    classNumber same_number_iff

abbrev CompressedQuotient := Quotient compressedSetoid

theorem coset_eq_iff (X Y : Skew14) :
    Quotient.mk compressedSetoid X = Quotient.mk compressedSetoid Y ↔
      InLieSpan8 (matSub X.val Y.val) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

def compressedBijection : Bijection CompressedQuotient (Fin (2 ^ 50)) :=
  descend compressedSetoid classNumber representative same_number_iff number_representative

/-- The additive index of the concrete lattice is exactly 2^50. -/
theorem cl40_exact_index : HasSize CompressedQuotient (2 ^ 50) :=
  ⟨compressedBijection⟩

theorem cl40_exact_index_decimal : HasSize CompressedQuotient 1125899906842624 :=
  cl40_exact_index

end Cl40ExactIndex

#print axioms Cl40ExactIndex.eight_iff_paired
#print axioms Cl40ExactIndex.span_is_skew
#print axioms Cl40ExactIndex.coset_eq_iff
#print axioms Cl40ExactIndex.cl40_exact_index
#print axioms Cl40ExactIndex.cl40_exact_index_decimal
