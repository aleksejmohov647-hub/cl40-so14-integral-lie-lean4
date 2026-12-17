import EvenClifford_06_Bridge

/-!
# Exact index for paired rotations

For m ≥ 2, the quotient of skew integral matrices of size 2m by
InGeneratedLattice m is explicitly in bijection with Fin (2 ^ (m*m+1)).
The equivalence relation is membership of X − Y in that lattice.
The code below reads back every field in the packing order of module 05.
It does not enumerate the classes or assume a count of the syndromes.
These are bijections of sets; no bitwise group law is asserted.
-/

namespace EvenClifford07ExactIndex

open EvenClifford01a
open EvenClifford05ExactQuotient

/-! Inverting the two triangular blocks, the vector and the final bit. -/

private def tri (r : Nat) := r * (r - 1) / 2

private theorem tri_step (r : Nat) : tri (r + 1) = tri r + r := by
  have h := length_packTri (r + 1) (fun _ _ => false) (r + 1) (Nat.le_refl _)
  rw [packTri, List.length_append, length_packTri, length_packTriCol] at h
  exact h.symm

private def bit (s : List Bool) (i : Nat) := s[i]?.getD false

private theorem nextBit (s : List Bool) (i : Nat) (hi : i < s.length) :
    s.take i ++ [bit s i] = s.take (i + 1) := by
  rw [List.take_succ_eq_append_getElem hi, bit, List.getElem?_eq_getElem hi]
  rfl

private def readTri (m : Nat) (s : List Bool) (p : Nat) (i j : Fin m) :=
  bit s (p + tri j.val + i.val)

private def readVec (m : Nat) (s : List Bool) (p : Nat) (i : Fin m) :=
  bit s (p + i.val)

private theorem readCol_ok (m : Nat) (s : List Bool) (p j : Nat) (hj : j < m)
    (k : Nat) (hk : k ≤ j) (hlen : p + tri j + k ≤ s.length) :
    s.take (p + tri j) ++ packTriCol m (readTri m s p) j hj k hk =
      s.take (p + tri j + k) := by
  induction k with
  | zero => rw [packTriCol, List.append_nil, Nat.add_zero]
  | succ k ih =>
    rw [packTriCol, ← List.append_assoc, ih (by omega) (by omega)]
    exact nextBit s (p + tri j + k) hlen

private theorem readTri_ok (m : Nat) (s : List Bool) (p r : Nat) (hr : r ≤ m)
    (hlen : p + tri r ≤ s.length) :
    s.take p ++ packTri m (readTri m s p) r hr = s.take (p + tri r) := by
  induction r with
  | zero => rw [packTri, List.append_nil]; rfl
  | succ r ih =>
    rw [tri_step, ← Nat.add_assoc] at hlen
    rw [packTri, ← List.append_assoc, ih (by omega) (by omega), tri_step, ← Nat.add_assoc]
    exact readCol_ok m s p r hr r (Nat.le_refl r) hlen

private theorem readVec_ok (m : Nat) (s : List Bool) (p r : Nat) (hr : r ≤ m)
    (hlen : p + r ≤ s.length) :
    s.take p ++ packVec m (readVec m s p) r hr = s.take (p + r) := by
  induction r with
  | zero => rw [packVec, List.append_nil, Nat.add_zero]
  | succ r ih =>
    rw [packVec, ← List.append_assoc, ih (by omega) (by omega)]
    exact nextBit s (p + r) hlen

/-- Only the strictly upper triangular entries of each array will be used. -/
def unpack (m : Nat) (s : List Bool) : BitSyndrome m where
  pairUpper := readTri m s 0
  pairCross := readTri m s (tri m)
  antiBit := readVec m s (tri m + tri m)
  tauBit := bit s (tri m + tri m + m)

theorem pack_unpack (m : Nat) (s : List Bool) (hs : s.length = quotientIndexLog2 m) :
    packBitSyndrome m (unpack m s) = s := by
  have len : s.length = tri m + tri m + m + 1 :=
    hs.trans (bitSyndrome_slot_count_eq_quotientIndexLog2 m).symm
  have h := readTri_ok m s 0 m (Nat.le_refl m) (by omega)
  rw [List.take_zero, List.nil_append, Nat.zero_add] at h
  unfold packBitSyndrome unpack
  rw [h, readTri_ok m s (tri m) m (Nat.le_refl m) (by omega),
    readVec_ok m s (tri m + tri m) m (Nat.le_refl m) (by omega),
    nextBit s _ (by omega), ← len, List.take_length]

theorem pack_normalize (m : Nat) (hm : 0 < m) (b : BitSyndrome m) :
    packBitSyndrome m (canonicalizeSyndrome m b) = packBitSyndrome m b := by
  apply (packBitSyndrome_eq_iff m _ _).mpr
  refine ⟨?_, ?_, fun _ => rfl, ?_⟩
  · intro i j hij
    exact ite_eq_left hij
  · intro i j hij
    exact ite_eq_left hij
  · exact ite_eq_left hm

/-! Fixed-width binary numerals, least significant bit first. -/

def number : List Bool → Nat
  | [] => 0
  | b :: bs => 2 * number bs + (if b then 1 else 0)

def digits : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, i => (i % 2 == 1) :: digits k (i / 2)

theorem number_lt (s : List Bool) : number s < 2 ^ s.length := by
  induction s with
  | nil => decide
  | cons b bs ih =>
    rw [List.length_cons, Nat.pow_succ, number]
    split <;> omega

theorem digits_length (k i : Nat) : (digits k i).length = k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [digits, List.length_cons, ih]

theorem number_digits (k i : Nat) (hi : i < 2 ^ k) : number (digits k i) = i := by
  induction k generalizing i with
  | zero =>
    rw [Nat.pow_zero] at hi
    change 0 = i
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at hi
    rw [digits, number, ih (i / 2) (by omega)]
    have he : (if i % 2 == 1 then 1 else 0) = i % 2 := by
      rcases Nat.mod_two_eq_zero_or_one i with h | h <;> rw [h] <;> rfl
    rw [he]
    exact Nat.div_add_mod i 2

theorem digits_number (s : List Bool) : digits s.length (number s) = s := by
  induction s with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons, number, digits]
    have h₁ : (2 * number bs + (if b then 1 else 0)) / 2 = number bs := by
      split <;> omega
    have h₂ : ((2 * number bs + (if b then 1 else 0)) % 2 == 1) = b := by
      cases b
      · change ((2 * number bs + 0) % 2 == 1) = false
        rw [show (2 * number bs + 0) % 2 = 0 by omega]
        rfl
      · change ((2 * number bs + 1) % 2 == 1) = true
        rw [show (2 * number bs + 1) % 2 = 1 by omega]
        rfl
    rw [h₁, h₂, ih]

/-! Cosets of the generated lattice. -/

abbrev Skew (m : Nat) := {X : Mat (2 * m) // IsSkew X}

def bits (m : Nat) (X : Skew m) : List Bool :=
  packBitSyndrome m (decodeBitSyndrome m X.val)

def matrixOfBits (m : Nat) (s : List Bool) : Skew m :=
  ⟨repMatrix m (unpack m s), isSkew_repMatrix m (unpack m s)⟩

theorem bits_length (m : Nat) (hm : 2 ≤ m) (X : Skew m) :
    (bits m X).length = m * m + 1 :=
  (length_packBitSyndrome m _).trans (quotientIndexLog2_eq_sq_add_one m (by omega))

/-- Every bit string of the required length is realized by a skew matrix. -/
theorem bits_matrixOfBits (m : Nat) (hm : 2 ≤ m) (s : List Bool)
    (hs : s.length = m * m + 1) : bits m (matrixOfBits m s) = s := by
  change packBitSyndrome m (decodeBitSyndrome m (repMatrix m (unpack m s))) = s
  rw [decodeBitSyndrome_repMatrix, pack_normalize m (by omega)]
  exact pack_unpack m s (hs.trans (quotientIndexLog2_eq_sq_add_one m (by omega)).symm)

/-- Equal strings characterize exactly the additive cosets. -/
theorem bits_eq_iff (m : Nat) (hm : 2 ≤ m) (X Y : Skew m) :
    bits m X = bits m Y ↔
      InGeneratedLattice m (EvenClifford01a.matSub X.val Y.val) := by
  exact (EvenClifford06Bridge.skew_coset_iff_packBitSyndrome_decode_eq
    m hm X.val Y.val X.property Y.property).symm.trans
      (inGeneratedLattice_iff_starSpanning m hm _).symm

/-- A zero-based class number and a representative for each number. -/
def rank (m : Nat) (hm : 2 ≤ m) (X : Skew m) : Fin (2 ^ (m * m + 1)) :=
  ⟨number (bits m X), by
    have h := number_lt (bits m X)
    rw [bits_length m hm X] at h
    exact h⟩

def unrank (m : Nat) (i : Fin (2 ^ (m * m + 1))) : Skew m :=
  matrixOfBits m (digits (m * m + 1) i.val)

theorem rank_unrank (m : Nat) (hm : 2 ≤ m) (i : Fin (2 ^ (m * m + 1))) :
    rank m hm (unrank m i) = i := by
  apply Fin.ext
  change number (bits m (matrixOfBits m (digits (m * m + 1) i.val))) = i.val
  rw [bits_matrixOfBits m hm _ (digits_length _ _)]
  exact number_digits _ _ i.isLt

theorem rank_eq_iff (m : Nat) (hm : 2 ≤ m) (X Y : Skew m) :
    rank m hm X = rank m hm Y ↔
      InGeneratedLattice m (EvenClifford01a.matSub X.val Y.val) := by
  rw [← bits_eq_iff m hm X Y]
  constructor
  · intro h
    have hn : number (bits m X) = number (bits m Y) := congrArg Fin.val h
    have hd := congrArg (digits (m * m + 1)) hn
    have aux (Z : Skew m) : digits (m * m + 1) (number (bits m Z)) = bits m Z := by
      rw [← bits_length m hm Z, digits_number]
    rw [aux X, aux Y] at hd
    exact hd
  · intro h
    exact Fin.ext (congrArg number h)

/-! Explicit two-sided inverses on actual Lean quotients. -/

structure Bijection (A B : Type) where
  forward : A → B
  backward : B → A
  left_inv : ∀ a, backward (forward a) = a
  right_inv : ∀ b, forward (backward b) = b

/-- Cardinality witnessed by an equivalence with the standard finite type. -/
def HasSize (A : Type) (n : Nat) : Prop := Nonempty (Bijection A (Fin n))

/-- Keep the original lattice relation as the defining relation. -/
def setoidVia {A B : Type} (R : A → A → Prop) (f : A → B)
    (hf : ∀ x y, f x = f y ↔ R x y) : Setoid A where
  r := R
  iseqv := {
    refl := fun x => (hf x x).mp rfl
    symm := fun {x y} h => (hf y x).mp ((hf x y).mpr h).symm
    trans := fun {x y z} h k => (hf x z).mp (((hf x y).mpr h).trans ((hf y z).mpr k))
  }

/-- A complete invariant with a section numbers the equivalence classes. -/
def descend {A B : Type} (s : Setoid A) (f : A → B) (g : B → A)
    (hf : ∀ x y, f x = f y ↔ s.r x y)
    (hg : ∀ i, f (g i) = i) : Bijection (Quotient s) B where
  forward := Quotient.lift f (fun x y h => (hf x y).mpr h)
  backward := fun i => Quotient.mk s (g i)
  left_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro x
    exact Quotient.sound (s := s) ((hf (g (f x)) x).mp (hg (f x)))
  right_inv := hg

def pairedSetoid (m : Nat) (hm : 2 ≤ m) : Setoid (Skew m) :=
  setoidVia (fun X Y : Skew m =>
    InGeneratedLattice m (EvenClifford01a.matSub X.val Y.val))
    (rank m hm) (rank_eq_iff m hm)

abbrev PairedQuotient (m : Nat) (hm : 2 ≤ m) := Quotient (pairedSetoid m hm)

/-- The same quotient, parametrized by *all* strings of the specified width. -/
def pairedBitsBijection (m : Nat) (hm : 2 ≤ m) :
    Bijection (PairedQuotient m hm) {s : List Bool // s.length = m * m + 1} :=
  descend (pairedSetoid m hm)
    (fun X => ⟨bits m X, bits_length m hm X⟩)
    (fun s => matrixOfBits m s.val)
    (by
      intro X Y
      constructor
      · intro h
        exact (bits_eq_iff m hm X Y).mp (congrArg Subtype.val h)
      · intro h
        exact Subtype.ext ((bits_eq_iff m hm X Y).mpr h))
    (fun s => Subtype.ext (bits_matrixOfBits m hm s.val s.property))

def pairedBijection (m : Nat) (hm : 2 ≤ m) :
    Bijection (PairedQuotient m hm) (Fin (2 ^ (m * m + 1))) :=
  descend (pairedSetoid m hm) (rank m hm) (unrank m) (rank_eq_iff m hm) (rank_unrank m hm)

/-- Index of the paired lattice among all integral skew matrices of size 2m. -/
theorem paired_exact_index (m : Nat) (hm : 2 ≤ m) :
    HasSize (PairedQuotient m hm) (2 ^ (m * m + 1)) :=
  ⟨pairedBijection m hm⟩

end EvenClifford07ExactIndex

#print axioms EvenClifford07ExactIndex.bits_matrixOfBits
#print axioms EvenClifford07ExactIndex.rank_eq_iff
#print axioms EvenClifford07ExactIndex.pairedBitsBijection
#print axioms EvenClifford07ExactIndex.paired_exact_index
