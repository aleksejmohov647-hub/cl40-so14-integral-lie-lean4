import «CliffordOdd_Blocks-v7»

/-!
Part 1 of 2. Concrete generation for odd n ≥ 3 in the block coordinates of
Theorem 1. See OddConcrete.odd_closure. Only the original 2n labels enter.
The companion OddWordBridge.lean checks the identification in every entry.
Keep the original filename CliffordOdd_Blocks-v7.lean (including the hyphen).

Tested with Lean 4.37.1 and CliffordOdd_Blocks-v7.lean from
https://github.com/aleksejmohov647-hub/cl40-so14-integral-lie-lean4/tree/d2c5034c8958fe3986736e94d83a943d12bed519
-/

/-!
Sign rules for the non-top generators on the first half of the odd block model.
We factor out a common minus sign. When U is i on odd masks and 1 on even
masks, the signed entries of U(iL)U* and U(iR)U* on input x are the original
Clifford signs times -(-1)^|x|. OddUpper.up restores the minus sign.
-/
namespace OddSigns
open CliffordOddStep15
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05.CliffordOddStep06.CliffordOddStep07.CliffordOddStep08.CliffordOddStep09.CliffordOddStep10

def left (d j x : Nat) : Int :=
  negOnePow (countBelow x d) * cliffordLeftSign j x

def right (d j x : Nat) : Int :=
  negOnePow (countBelow x d) * cliffordRightSign d j x

private theorem product_sq {u v : Int} (hu : u * u = 1) (hv : v * v = 1) :
    u * v * (u * v) = 1 := by
  rw [Int.mul_assoc, ← Int.mul_assoc v, Int.mul_comm v u, Int.mul_assoc u v,
    hv, Int.mul_one, hu]

theorem left_sq (d j x : Nat) : left d j x * left d j x = 1 :=
  product_sq (negOnePow_sq _) (cliffordLeftSign_sq j x)

theorem right_sq (d j x : Nat) : right d j x * right d j x = 1 :=
  product_sq (negOnePow_sq _) (cliffordRightSign_sq d j x)

private theorem count_mono (x k d : Nat) (h : k ≤ d) :
    countBelow x k ≤ countBelow x d := by
  induction d with
  | zero => have hk : k = 0 := by omega
            exact hk ▸ Nat.le_refl _
  | succ d ih =>
    by_cases he : k = d + 1
    · rw [he]; exact Nat.le_refl _
    · have := ih (by omega)
      conv => rhs; rw [countBelow]
      omega

/-- After the parity change, the right sign counts bits up to and including j. -/
theorem right_eq {d j : Nat} (hj : j < d) (x : Nat) :
    right d j x = negOnePow (countBelow x (j + 1)) := by
  let a := countBelow x (j + 1)
  let b := countBelow x d - a
  have he : negOnePow (countBelow x d) = negOnePow a * negOnePow b := by
    rw [← negOnePow_add, Nat.add_sub_of_le (count_mono x (j+1) d hj)]
  unfold right
  rw [he, Int.mul_assoc]
  change negOnePow a * (negOnePow b * negOnePow b) = negOnePow a
  rw [negOnePow_sq, Int.mul_one]

private theorem parity_flip {d j : Nat} (hj : j < d) (x : Nat) :
    negOnePow (countBelow (x ^^^ (2^j)) d) = -negOnePow (countBelow x d) := by
  have h := countBelow_flipBit_gt (j := j) (mask := x) d hj
  rw [flipBit, Nat.one_shiftLeft] at h
  unfold negOnePow
  cases hbit : x.testBit j <;> simp [hbit] at h <;> split <;> split <;> omega

private theorem parity_same {d j : Nat} (hj : d ≤ j) (x : Nat) :
    negOnePow (countBelow (x ^^^ (2^j)) d) = negOnePow (countBelow x d) := by
  have h := countBelow_flipBit_le (j := j) (mask := x) d hj
  rw [flipBit, Nat.one_shiftLeft] at h
  rw [h]

theorem left_flip {d j : Nat} (hj : j < d) (x : Nat) :
    left d j (x ^^^ (2^j)) = -left d j x := by
  unfold left cliffordLeftSign
  rw [parity_flip hj, parity_same (Nat.le_refl j), Int.neg_mul]

theorem right_flip {d j : Nat} (hj : j < d) (x : Nat) :
    right d j (x ^^^ (2^j)) = -right d j x := by
  rw [right_eq hj, right_eq hj, parity_flip (Nat.lt_succ_self j)]

/-- The two path signs agree on the full cube, before deletion of the empty mask. -/
theorem mixed {d i j : Nat} (_hi : i < d) (hj : j < d) (x : Nat) :
    left d i (x ^^^ (2^j)) * right d j x =
    right d j (x ^^^ (2^i)) * left d i x := by
  rw [right_eq hj, right_eq hj]
  unfold left cliffordLeftSign
  rw [parity_flip hj]
  by_cases hij : i ≤ j
  · rw [parity_same hij, parity_flip (show i < j+1 by omega), Int.neg_mul,
      Int.neg_mul, Int.neg_mul, Int.mul_comm]
  · rw [parity_flip (show j < i by omega), parity_same (show j+1 ≤ i by omega),
      Int.neg_mul_neg, Int.mul_comm]

end OddSigns

/-!
The boundary commutator on the nonempty masks of a d-cube.

In zero-based matrix coordinates the mask for index r is r.val + 1.
For commuting signed flips on the full cube, deleting the empty mask
leaves a commutator supported on two singletons. Its coefficient is
the product of the two signs at the empty mask. This proof works in
every dimension and uses no division.
-/

namespace OddBoundary

open CliffordOdd
open CliffordOddStep01
open CliffordOddStep02
open CliffordOddStep03
open CliffordOddStep04
open CliffordOddStep05

/-- Column c is the image of mask c.val + 1, dropping the empty output. -/
def flipMat (d j : Nat) (s : Nat → Int) : Mat (2^d - 1) :=
  fun r c => if r.val + 1 = ((c.val + 1) ^^^ (2^j)) then s (c.val + 1) else 0

/-- The intermediate mask is unique, and may be the deleted one. -/
private theorem product {d i j : Nat} (hj : j < d) (L R : Nat → Int)
    (r c : Fin (2^d - 1)) :
    matMul (flipMat d i L) (flipMat d j R) r c =
      let t := (c.val + 1) ^^^ (2^j)
      if t = 0 then 0
      else if r.val + 1 = (t ^^^ (2^i)) then L t * R (c.val + 1) else 0 := by
  let t := (c.val + 1) ^^^ (2^j)
  have ht : t < 2^d := Nat.xor_lt_two_pow (by omega) (Nat.pow_lt_pow_right (by decide) hj)
  unfold matMul
  by_cases hz : t = 0
  · simp [flipMat, show (c.val + 1) ^^^ (2^j) = 0 from hz, sumFin_zero]
  · let z := if r.val + 1 = (t ^^^ (2^i)) then L t * R (c.val + 1) else (0 : Int)
    have heq : (fun k : Nat => if hk : k < 2^d - 1 then
        flipMat d i L r ⟨k, hk⟩ * flipMat d j R ⟨k, hk⟩ c else 0) =
        (fun k => if k = t - 1 then z else 0) := by
      funext k
      by_cases hk : k < 2^d - 1
      · rw [dite_eq_left hk]
        by_cases he : k = t - 1
        · have hs : k + 1 = t := by omega
          rw [ite_eq_left he]
          dsimp only [flipMat, z]
          rw [hs, ite_eq_left (show t = (c.val + 1) ^^^ (2^j) from rfl)]
          split <;> simp
        · have hs : k + 1 ≠ (c.val + 1) ^^^ (2^j) := by change k + 1 ≠ t; omega
          rw [ite_eq_right he]
          dsimp only [flipMat]
          rw [ite_eq_right hs, Int.mul_zero]
      · rw [dite_eq_right hk, ite_eq_right (show k ≠ t - 1 by omega)]
    rw [heq, sumFin_delta, ite_eq_left (show t - 1 < 2^d - 1 by omega)]
    exact (ite_eq_right hz).symm

/-- The compressed product equals the full product plus a boundary correction. -/
private theorem product_plus_boundary {d i j : Nat} (hj : j < d) (L R : Nat → Int)
    (hRj : R (2^j) = -R 0) (a b : Fin (2^d-1))
    (ha : a.val+1 = 2^i) (hb : b.val+1 = 2^j) (r c : Fin (2^d-1)) :
    matMul (flipMat d i L) (flipMat d j R) r c =
      (if r.val+1 = ((c.val+1) ^^^ (2^j) ^^^ (2^i))
       then L ((c.val+1) ^^^ (2^j)) * R (c.val+1) else 0) +
      (if r = a ∧ c = b then L 0 * R 0 else 0) := by
  rw [product hj]
  by_cases hc : c = b
  · subst c
    simp only [hb, Nat.xor_self, Nat.zero_xor, ite_true, hRj, Int.mul_neg, and_true]
    have hr : r.val + 1 = 2^i ↔ r = a := by rw [← ha, Fin.ext_iff]; omega
    simp only [hr]
    split <;> omega
  · have hne : (c.val + 1) ^^^ (2^j) ≠ 0 := by
      intro h
      have hh := congrArg (fun z : Nat => z ^^^ (2^j)) h
      simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at hh
      exact hc (Fin.ext (by omega))
    simp [hc, hne]

/-- A single commutator isolates the rotation connecting the two singleton masks. -/
theorem singleton_comm {d i j : Nat} (hi : i < d) (hj : j < d) (L R : Nat → Int)
    (hLi : L (2^i) = -L 0) (hRj : R (2^j) = -R 0)
    (hcomm : ∀ x : Nat, x < 2^d → L (x ^^^ (2^j)) * R x = R (x ^^^ (2^i)) * L x)
    (a b : Fin (2^d-1)) (ha : a.val+1 = 2^i) (hb : b.val+1 = 2^j) :
    matComm (flipMat d i L) (flipMat d j R) = matScale (L 0 * R 0) (elemSkew a b) := by
  funext r c
  unfold matComm matSub matScale elemSkew
  rw [product_plus_boundary hj L R hRj a b ha hb,
      product_plus_boundary hi R L hLi b a hb ha,
      hcomm (c.val+1) (by omega), Nat.xor_assoc, Nat.xor_comm (2^j) (2^i),
      ← Nat.xor_assoc, Int.mul_comm (R 0) (L 0), Int.mul_sub]
  repeat' first | split | simp only [Int.mul_one, Int.mul_zero] | omega

/-- Unit normalization puts the singleton rotation in the upper-block closure. -/
theorem singleton_mem {d : Nat} {ε : Int} {gen : BlockHD (2^d - 1) → Prop}
    {i j : Nat} (hi : i < d) (hj : j < d) (L R : Nat → Int)
    (hL0 : L 0 * L 0 = 1) (hR0 : R 0 * R 0 = 1)
    (hLi : L (2^i) = -L 0) (hRj : R (2^j) = -R 0)
    (hcomm : ∀ x : Nat, x < 2^d → L (x ^^^ (2^j)) * R x = R (x ^^^ (2^i)) * L x)
    (hL : InDyadicLie ε gen (upperBlock (flipMat d i L)))
    (hR : InDyadicLie ε gen (upperBlock (flipMat d j R)))
    (a b : Fin (2^d-1)) (ha : a.val+1 = 2^i) (hb : b.val+1 = 2^j) :
    InDyadicLie ε gen (upperBlock (elemSkew a b)) := by
  have h := InDyadicLie.comm hL hR
  rw [blockComm_upper_upper, singleton_comm hi hj L R hLi hRj hcomm a b ha hb] at h
  have hh := InDyadicLie.smul (L 0 * R 0) h
  have hsq : L 0 * R 0 * (L 0 * R 0) = 1 := by
    rw [← Int.mul_assoc, Int.mul_right_comm (L 0) (R 0) (L 0), hL0, Int.one_mul, hR0]
  have hid : blockScale (L 0 * R 0) (upperBlock (matScale (L 0 * R 0) (elemSkew a b))) =
      upperBlock (elemSkew a b) := by
    dsimp only [blockScale, upperBlock]
    congr 1 <;> funext r c <;> simp [matScale, matZero, ← Int.mul_assoc, hsq]
  exact hid ▸ hh

#print axioms singleton_mem

end OddBoundary

/-!
Extract the off-diagonal seed for either sign of the odd block model.
If D has an isolated row s and D(p,p) = 0, the two brackets below
select its single coefficient D(p,q). No matching assumption is needed.
-/

namespace OddSeed
open CliffordOdd
open CliffordOddStep01
open CliffordOddStep02
open CliffordOddStep03
open CliffordOddStep04
open CliffordOddStep05
open CliffordOddStep06
open CliffordOddStep19
open CliffordOddStep20a1

variable {m : Nat} {ε : Int} {gen : BlockHD m → Prop}

private theorem skew_mul (a b : Fin m) (D : Mat m) (r c : Fin m) :
    matMul (elemSkew a b) D r c =
      (if r = a then D b c else 0) - (if r = b then D a c else 0) := by
  let f (x y : Fin m) (k : Nat) : Int :=
    if k = y.val then (if r = x then D y c else 0) else 0
  have pick (x y : Fin m) : sumFin m (f x y) = (if r = x then D y c else 0) := by
    unfold f
    rw [sumFin_delta, ite_eq_left y.isLt]
  rw [← pick a b, ← pick b a, Int.sub_eq_add_neg]
  have negsum (k : Nat) (g : Nat → Int) : -(sumFin k g) = sumFin k (fun i => -g i) := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [sumFin, ← ih]; omega
  rw [negsum, ← sumFin_add20]
  unfold matMul
  apply sumFin_congr20
  intro k hk
  rw [dite_eq_left hk]
  have term (x y : Fin m) :
      (if r = x ∧ (⟨k, hk⟩ : Fin m) = y then (1 : Int) else 0) * D ⟨k, hk⟩ c =
        f x y k := by
    by_cases h : k = y.val
    · have he : (⟨k, hk⟩ : Fin m) = y := Fin.ext h
      by_cases hr : r = x <;> simp [f, h, hr]
    · have he : (⟨k, hk⟩ : Fin m) ≠ y := fun e => h (congrArg Fin.val e)
      simp [he, f, h]
  unfold elemSkew
  rw [Int.sub_mul, term, term, Int.sub_eq_add_neg]

/-- Entry formula for the commutator with an elementary skew rotation. -/
theorem skew_comm (a b : Fin m) (D : Mat m) (r c : Fin m) :
    matComm (elemSkew a b) D r c =
      (if r = a then D b c else 0) - (if r = b then D a c else 0) -
      ((if c = b then D r a else 0) - (if c = a then D r b else 0)) := by
  have ht : matTranspose (elemSkew a b) = elemSkew b a := by
    funext i j
    simp [elemSkew, matTranspose, and_comm]
  unfold matComm matSub
  rw [skew_mul, matMul_transpose D _ c r, ht, skew_mul]
  rfl

/-- Two brackets move the coefficient D(p,q) onto the isolated edge (s,p). -/
theorem extract_entry {s p q : Fin m} (hsp : s ≠ p) (hsq : s ≠ q)
    {D : Mat m} (hD : IsEpsSym ε D) (hs : ∀ j, D s j = 0) (hpp : D p p = 0) :
    matComm (elemSkew p q) (matComm (elemSkew s p) D) =
      matScale (D p q) (elemD ε s p) := by
  have hs' (i : Fin m) : D i s = 0 := by rw [hD s i, hs, Int.mul_zero, Int.neg_zero]
  funext r c
  rw [skew_comm]
  simp only [skew_comm, hsp.symm, hsq.symm, hs, hs', hpp, hD p q,
    ↓reduceIte, ite_self, Int.sub_zero, Int.zero_sub, Int.neg_neg,
    matScale, elemD, elemUnit_eq_ite]
  by_cases hrp : r = p <;> by_cases hrs : r = s <;>
    by_cases hcp : c = p <;> by_cases hcs : c = s <;>
    simp [hrp, hrs, hcp, hcs, Int.mul_neg, Int.mul_comm, hsp, hsp.symm] <;> omega

/-- The two relevant upper rotations and one lower matrix suffice. -/
theorem seed_of_two_rotations {s p q : Fin m} (hsp : s ≠ p) (hsq : s ≠ q)
    {D : Mat m} (hD : IsEpsSym ε D) (hs : ∀ j, D s j = 0)
    (hpp : D p p = 0) (hpqu : D p q = 1 ∨ D p q = -1)
    (hspMem : InDyadicLie ε gen (upperBlock (elemSkew s p)))
    (hpqMem : InDyadicLie ε gen (upperBlock (elemSkew p q)))
    (hmem : InDyadicLie ε gen (lowerBlock D)) :
    InDyadicLie ε gen (lowerBlock (elemD ε s p)) := by
  have h := InDyadicLie.comm hpqMem (InDyadicLie.comm hspMem hmem)
  rw [blockComm_upper_lower, blockComm_upper_lower, extract_entry hsp hsq hD hs hpp] at h
  have eq : lowerBlock (matScale (D p q) (elemD ε s p)) =
      blockScale (D p q) (lowerBlock (elemD ε s p)) := by
    simp [lowerBlock, blockScale]
    funext r c
    simp [matScale, matZero]
  rw [eq] at h
  have h' := InDyadicLie.smul (D p q) h
  rw [blockScale_mul, eps_sq_eq_one_of_unit hpqu, blockScale_one] at h'
  exact h'

/-- Supply the seed required by Step20b2 directly from an isolated row. -/
theorem seed_of_isolated (_hε : ε = 1 ∨ ε = -1)
    (hskew : ∀ a b : Fin m, a.val < b.val →
      InDyadicLie ε gen (upperBlock (elemSkew a b)))
    {s p q : Fin m} (hsp : s ≠ p) (hsq : s ≠ q) (_hpq : p ≠ q)
    {D : Mat m} (hD : IsEpsSym ε D) (hs : ∀ j, D s j = 0)
    (hpp : D p p = 0) (hpqu : D p q = 1 ∨ D p q = -1)
    (hmem : InDyadicLie ε gen (lowerBlock D)) :
    InDyadicLie ε gen (lowerBlock (elemD ε s p)) := by
  exact seed_of_two_rotations hsp hsq hD hs hpp hpqu
    (upper_elemSkew_mem hskew s p) (upper_elemSkew_mem hskew p q) hmem

/-- Step20b2 with the elementary seed replaced by a single lower generator. -/
theorem closure_of_isolated (hε : ε = 1 ∨ ε = -1)
    (hgen : ∀ x, gen x → IsAdmissibleBlock ε x)
    (hskew : ∀ a b : Fin m, a.val < b.val →
      InDyadicLie ε gen (upperBlock (elemSkew a b)))
    {s p q : Fin m} (hsp : s ≠ p) (hsq : s ≠ q) (hpq : p ≠ q)
    {D : Mat m} (hDgen : gen (lowerBlock D))
    (hs : ∀ j, D s j = 0) (hpp : D p p = 0) (hpqu : D p q = 1 ∨ D p q = -1)
    (x : BlockHD m) :
    InDyadicLie ε gen x ↔ IsAdmissibleBlock ε x := by
  have hD : IsEpsSym ε D := (hgen _ hDgen).2.1
  exact CliffordOddStep20b2.inDyadicLie_iff_isAdmissibleBlock hε hgen hskew hsp
    (seed_of_isolated hε hskew hsp hsq hpq hD hs hpp hpqu (.ofGen hDgen)) x

#print axioms seed_of_isolated
#print axioms closure_of_isolated
end OddSeed

/-!
Upper-block generation on the punctured Boolean cube.

A coordinate flip is a signed matching. It is zero at the singleton indexed
by its own bit. Bracketing with a rotation through this isolated singleton
extracts a single edge. Induction on the numerical mask then reaches every
vertex starting from the singleton rotations.
-/

namespace OddTree

open CliffordOdd
open CliffordOddStep01
open CliffordOddStep02
open CliffordOddStep03
open CliffordOddStep04
open CliffordOddStep05
open CliffordOddStep06
open CliffordOddStep15

variable {m : Nat} {ε : Int} {gen : BlockHD m → Prop}

/-- Membership of the elementary rotation on an oriented upper edge. -/
abbrev Edge (ε : Int) (gen : BlockHD m → Prop) (a b : Fin m) :=
  InDyadicLie ε gen (upperBlock (elemSkew a b))

theorem reverse {a b : Fin m} (h : Edge ε gen a b) : Edge ε gen b a := by
  have he : upperBlock (elemSkew b a) = blockScale (-1) (upperBlock (elemSkew a b)) := by
    dsimp only [upperBlock, blockScale]
    congr 1
    funext r c
    dsimp only [matScale]
    rw [elemSkew_swap a b, Int.neg_one_mul]
  unfold Edge
  rw [he]
  exact InDyadicLie.neg h

theorem join {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hu : Edge ε gen a b) (hv : Edge ε gen b c) : Edge ε gen a c := by
  have e (i j : Fin m) : elemD 1 i j = elemSkew i j :=
    funext fun r => funext fun s => elemD_one_eq_elemSkew i j r s
  have he : matComm (elemSkew a b) (elemSkew b c) = elemSkew a c := by
    rw [← e b c, ← e a c]
    funext r s
    exact matComm_elemSkew_elemD_left 1 hab hac hbc r s
  have h := InDyadicLie.comm hu hv
  rw [blockComm_upper_upper, he] at h
  exact h

/-- It suffices to add a single edge from each new vertex into the part
    already reached. Its construction may use all earlier rotations. -/
theorem hskew_of_growth
    (grow : ∀ b : Fin m, 0 < b.val →
      (∀ a c : Fin m, a ≠ c → a.val < b.val → c.val < b.val → Edge ε gen a c) →
      ∃ a : Fin m, a.val < b.val ∧ Edge ε gen a b) :
    ∀ a b : Fin m, a.val < b.val → Edge ε gen a b := by
  have step (k : Nat) : ∀ a b : Fin m, a.val < b.val → b.val < k → Edge ε gen a b := by
    induction k with
    | zero => intro a b hab hk; omega
    | succ k ih =>
      intro a b hab hk
      have old (u v : Fin m) (hne : u ≠ v) (hu : u.val < b.val) (hv : v.val < b.val) :
          Edge ε gen u v := by
        have hne' : u.val ≠ v.val := fun e => hne (Fin.ext e)
        by_cases h : u.val < v.val
        · exact ih u v h (by omega)
        · exact reverse (ih v u (by omega) (by omega))
      obtain ⟨p, hp, e⟩ := grow b (by omega) old
      by_cases h : a = p
      · exact h.symm ▸ e
      · exact join h (by omega) (by omega) (old a p h hab hp) e
  exact fun a b hab => step m a b hab b.isLt

/-- A spanning tree with a smaller parent at every positive index suffices. -/
theorem hskew_of_parents
    (parent : ∀ b : Fin m, 0 < b.val → ∃ a : Fin m, a.val < b.val ∧ Edge ε gen a b) :
    ∀ a b : Fin m, a.val < b.val → Edge ε gen a b :=
  hskew_of_growth (fun b h _ => parent b h)

/-- Adding a new highest bit agrees with the mask convention of Step 15. -/
theorem flip_high {x j : Nat} (hx : x < 2 ^ j) : flipBit j x = x + 2 ^ j := by
  rw [← Nat.or_two_pow_eq_add_of_lt hx]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_flipBit, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases h : i = j
  · subst i
    simp [Nat.testBit_lt_two_pow hx]
  · simp [h, Ne.symm h]

/-- If a matching vanishes at s and has the unique partner q at row p,
    its bracket with F(s,p) extracts F(s,q) up to the matching sign. -/
theorem extend_matching {s p q : Fin m} {A : Mat m}
    (hmem : InDyadicLie ε gen (upperBlock A)) (hsk : IsSkew A)
    (hs : ∀ c, A s c = 0) (hp : ∀ c, c ≠ q → A p c = 0)
    (hu : A p q = 1 ∨ A p q = -1) (he : Edge ε gen s p) :
    Edge ε gen s q := by
  have hrow (c : Fin m) : A p c = if c = q then A p q else 0 := by
    by_cases h : c = q
    · simp [h]
    · simp [h, hp c h]
  have ident : matComm (elemSkew s p) A = matScale (A p q) (elemSkew s q) := by
    funext r c
    rw [OddSeed.skew_comm, hsk s r, hsk p r, hs, hs, hrow c, hrow r]
    have hsq : s ≠ q := by intro h; rw [← h] at hu; have h0 := hsk s p; rw [hs] at h0; omega
    by_cases hrs : r = s <;> by_cases hrq : r = q <;>
      by_cases hcs : c = s <;> by_cases hcq : c = q <;>
      simp [hsq, hsq.symm, hrs, hrq, hcs, hcq, elemSkew, matScale] <;> omega
  have h := InDyadicLie.comm he hmem
  rw [blockComm_upper_upper, ident] at h
  have eq : upperBlock (matScale (A p q) (elemSkew s q)) =
      blockScale (A p q) (upperBlock (elemSkew s q)) := by
    dsimp only [upperBlock, blockScale]
    congr 1
    funext r c
    simp [matScale, matZero]
  rw [eq] at h
  have h' := InDyadicLie.smul (A p q) h
  rw [blockScale_mul, eps_sq_eq_one_of_unit hu, blockScale_one] at h'
  exact h'

/-- The nonzero d-bit words are indexed by their masks minus one.
    It suffices to have singleton rotations and the d signed bit flips.
    No individual rotation along a cube edge is assumed. -/
theorem hskew_of_cube {d : Nat} {gen : BlockHD (2 ^ d - 1) → Prop}
    (singles : ∀ a b : Fin (2 ^ d - 1), ∀ i j : Nat, i < d → j < d →
      a.val + 1 = 2 ^ i → b.val + 1 = 2 ^ j → Edge ε gen a b)
    (flips : ∀ j : Nat, j < d → ∃ A : Mat (2 ^ d - 1),
      InDyadicLie ε gen (upperBlock A) ∧ IsSkew A ∧ ∀ r c : Fin (2 ^ d - 1),
        (c.val + 1 = flipBit j (r.val + 1) → A r c = 1 ∨ A r c = -1) ∧
        (c.val + 1 ≠ flipBit j (r.val + 1) → A r c = 0)) :
    ∀ a b : Fin (2 ^ d - 1), a.val < b.val → Edge ε gen a b := by
  apply hskew_of_growth
  intro b hb old
  let j := (b.val + 1).log2
  have hj : j < d := (Nat.log2_lt (Nat.succ_ne_zero b.val)).2 (by omega)
  have hlo : 2 ^ j ≤ b.val + 1 := Nat.log2_self_le (Nat.succ_ne_zero _)
  have hhi : b.val + 1 < 2 ^ j * 2 := by
    rw [← Nat.pow_succ]
    exact Nat.lt_log2_self
  by_cases he : b.val + 1 = 2 ^ j
  · let z : Fin (2 ^ d - 1) := ⟨0, by omega⟩
    exact ⟨z, hb, singles z b 0 j (by omega) hj rfl he⟩
  · have hpos : 0 < 2 ^ j := Nat.pow_pos (by decide)
    let s : Fin (2 ^ d - 1) := ⟨2 ^ j - 1, by omega⟩
    let p : Fin (2 ^ d - 1) := ⟨b.val - 2 ^ j, by omega⟩
    have hs : s.val + 1 = 2 ^ j := by dsimp [s]; omega
    have hp : p.val + 1 + 2 ^ j = b.val + 1 := by dsimp [p]; omega
    have sp : Edge ε gen s p := old s p (by omega) (by omega) (by omega)
    have zero : flipBit j (s.val + 1) = 0 := by
      rw [hs, flipBit, Nat.one_shiftLeft, Nat.xor_self]
    have step : flipBit j (p.val + 1) = b.val + 1 :=
      (flip_high (by omega : p.val + 1 < 2 ^ j)).trans hp
    obtain ⟨A, hA, hsk, hrow⟩ := flips j hj
    refine ⟨s, by omega, extend_matching hA hsk ?_ ?_ ((hrow p b).1 step.symm) sp⟩
    · exact fun c => (hrow s c).2 (by omega)
    · exact fun c h => (hrow p c).2 (by omega)

#print axioms hskew_of_cube

end OddTree

/-!
Upper generators on the nonempty masks of the d-cube, d = n - 1.
The choice false denotes left multiplication, true denotes right multiplication.
We use the convention U(iL)U* and U(iR)U*, with U acting by i on odd masks.
-/

namespace OddUpper

open CliffordOdd
open CliffordOddStep01
open CliffordOddStep02
open CliffordOddStep03
open CliffordOddStep15

def up (d j : Nat) (rightSide : Bool) : Mat (2^d-1) :=
  OddBoundary.flipMat d j
    (fun x => -(if rightSide then OddSigns.right d j x else OddSigns.left d j x))

private theorem swap {r c j : Nat} :
    r = (c ^^^ (2^j)) ↔ c = (r ^^^ (2^j)) := by
  constructor <;> intro h <;> rw [h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem up_skew {d j : Nat} (hj : j < d) (b : Bool) : IsSkew (up d j b) := by
  intro r c
  unfold up OddBoundary.flipMat
  by_cases h : c.val + 1 = ((r.val + 1) ^^^ (2^j))
  · rw [ite_eq_left h, ite_eq_left (swap.mp h), h]
    cases b <;> simp [OddSigns.left_flip hj, OddSigns.right_flip hj]
  · rw [ite_eq_right h, ite_eq_right (mt swap.mpr h), Int.neg_zero]

private theorem left_unit (d j x : Nat) :
    -OddSigns.left d j x = 1 ∨ -OddSigns.left d j x = -1 := by
  open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05.CliffordOddStep06.CliffordOddStep07.CliffordOddStep08.CliffordOddStep09.CliffordOddStep10 in
    unfold OddSigns.left cliffordLeftSign negOnePow
  split <;> split <;> decide

/-- All upper elementary rotations follow from the two families of compressed
    flips. The proof uses the missing empty mask to start the induction. -/
theorem all_skew {d : Nat} {ε : Int} {gen : BlockHD (2^d-1) → Prop}
    (hu : ∀ j : Nat, j < d → ∀ b : Bool, gen (upperBlock (up d j b))) :
    ∀ a b : Fin (2^d-1), a.val < b.val →
      InDyadicLie ε gen (upperBlock (elemSkew a b)) := by
  apply OddTree.hskew_of_cube
  · intro a b i j hi hj ha hb
    refine OddBoundary.singleton_mem hi hj
      (fun x => -OddSigns.left d i x) (fun x => -OddSigns.right d j x)
      ?_ ?_ ?_ ?_ ?_ (.ofGen (hu i hi false)) (.ofGen (hu j hj true)) a b ha hb
    · exact (Int.neg_mul_neg _ _).trans (OddSigns.left_sq _ _ _)
    · exact (Int.neg_mul_neg _ _).trans (OddSigns.right_sq _ _ _)
    · simpa only [Nat.zero_xor] using congrArg (fun z : Int => -z) (OddSigns.left_flip hi 0)
    · simpa only [Nat.zero_xor] using congrArg (fun z : Int => -z) (OddSigns.right_flip hj 0)
    · intro x _
      simp only [Int.neg_mul_neg, OddSigns.mixed hi hj]
  · intro j hj
    refine ⟨up d j false, .ofGen (hu j hj false), up_skew hj false, ?_⟩
    intro r c
    simp only [flipBit, Nat.one_shiftLeft, up, OddBoundary.flipMat, Bool.false_eq_true,
      ite_false]
    constructor
    · intro h
      rw [ite_eq_left (swap.mp h)]
      exact left_unit _ _ _
    · intro h
      exact ite_eq_right (mt swap.mpr h)

#print axioms up_skew
#print axioms all_skew

end OddUpper

/-!
For n = d + 1 odd use zero-based bit indices. Pair the base word x with
-t(x) times its full complement, where t(x) counts the even positions
with a minus sign. This choice agrees with J = i U L_ω U*, U_odd = i.
The top generators act between the two halves.
-/
namespace OddVolume
open CliffordOdd CliffordOddStep15 CliffordOddStep18 CliffordOddStep19
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05.CliffordOddStep06.CliffordOddStep07.CliffordOddStep08.CliffordOddStep09.CliffordOddStep10

def evens (x : Nat) : Nat → Nat
 | 0 => 0
 | k+1 => evens x k + (if k % 2 = 0 ∧ x.testBit k then 1 else 0)

def t (d x : Nat) := negOnePow (evens x d)
def parity (d x : Nat) := negOnePow (countBelow x d)

theorem t_sq (d x : Nat) : t d x * t d x = 1 := negOnePow_sq _

theorem flip_t {d j : Nat} (hj : j < d) (x : Nat) :
    t d (x ^^^ (2^j)) = (if j%2 = 0 then -1 else 1) * t d x := by
  have hb (k : Nat) : (x ^^^ (2^j)).testBit k =
      if k = j then !x.testBit k else x.testBit k := by
    simpa [flipBit, Nat.one_shiftLeft] using testBit_flipBit j x k
  have h0 (k : Nat) (hk : k ≤ j) : evens (x ^^^ (2^j)) k = evens x k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [evens, ih (by omega), hb, ite_eq_right (show k ≠ j by omega)]
  have he (k : Nat) (hk : j < k) :
      evens (x ^^^ (2^j)) k + (if j%2 = 0 ∧ x.testBit j then 1 else 0) =
      evens x k + (if j%2 = 0 ∧ !x.testBit j then 1 else 0) := by
    induction k with
    | zero => omega
    | succ k ih =>
      simp only [evens, hb]
      by_cases h : k = j
      · subst k
        rw [h0 _ (by omega), ite_eq_left rfl]
        omega
      · rw [ite_eq_right h]
        have := ih (by omega)
        omega
  have := he d hj
  unfold t negOnePow
  by_cases h : j % 2 = 0
  · cases b : x.testBit j <;> simp [h,b] at * <;> split <;> split <;> omega
  · simp [h] at this ⊢
    rw [this]

theorem counts {d x y : Nat} (hx : x < 2^d) (hxy : x+y = 2^d-1) :
    evens x d + evens y d = (d+1)/2 ∧ countBelow x d + countBelow y d = d := by
  have hc : y = CliffordOddStep16.compMask d x := by
    rw [← compMask_eq_bit hx]; unfold CliffordOdd.compMask; omega
  have aux (k : Nat) (hk : k ≤ d) :
      evens x k + evens y k = (k+1)/2 ∧ countBelow x k + countBelow y k = k := by
    induction k with
    | zero => exact ⟨rfl,rfl⟩
    | succ k ih =>
      have hh := ih (by omega)
      have hbit : y.testBit k = !x.testBit k := by
        rw [hc, CliffordOddStep16.testBit_compMask (by omega)]
      simp only [evens, countBelow, hbit]
      cases b : x.testBit k <;> by_cases he : k%2=0 <;> simp [he] <;> omega
  exact aux d (Nat.le_refl _)

theorem complement {d x y : Nat} (hd : d%2 = 0) (hx : x < 2^d) (hxy : x+y = 2^d-1) :
    t d y = -(oddEps (d+1) * t d x) ∧ parity d y = parity d x := by
  obtain ⟨he,hc⟩ := counts hx hxy
  unfold t parity negOnePow oddEps
  constructor
  · split <;> split <;> split <;> omega
  · split <;> split <;> omega

/-- Left and right top-bit blocks, with rows and columns numbered from mask 1. -/
def top (d : Nat) (b : Bool) : Mat (2^d-1) := fun r c =>
  if r.val+1 + (c.val+1) = 2^d-1 then
    t d (r.val+1) * (if b then parity d (c.val+1) else 1)
  else 0

theorem top_sym {d : Nat} (hd : d%2 = 0) (b : Bool) :
    IsEpsSym (oddEps (d+1)) (top d b) := by
  intro r c
  unfold top
  by_cases h : r.val+1 + (c.val+1) = 2^d-1
  · rw [ite_eq_left (by omega), ite_eq_left h]
    obtain ⟨ht,hp⟩ := complement hd (by omega : r.val+1 < 2^d) h
    rw [ht, hp, Int.neg_mul, Int.mul_assoc]
  · rw [ite_eq_right (by omega), ite_eq_right h, Int.mul_zero, Int.neg_zero]

theorem top_diag {d : Nat} (hd : 2 ≤ d) (b : Bool) (r : Fin (2^d-1)) :
    top d b r r = 0 := by
  have he : 2^d = 2^(d-1)*2 := by
    conv => lhs; rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), Nat.pow_succ]
  unfold top
  rw [ite_eq_right (by omega)]

theorem top_trace {d : Nat} (hd : 2 ≤ d) (b : Bool) :
    matTrace (top d b) = 0 := by
  unfold matTrace
  suffices ∀ k, sumFin k (fun i => if h : i < 2^d-1 then
      top d b ⟨i,h⟩ ⟨i,h⟩ else 0) = 0 from this _
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [sumFin, ih]; simp only [top_diag hd, dite_eq_ite, ite_self, Int.add_zero]

end OddVolume

/-!
The actual generator family has only 2(d+1) labels. No elementary rotations
are given as generators. The closure uses the base file's InDyadicLie.
-/
namespace OddConcrete
open CliffordOdd CliffordOddStep01 CliffordOddStep02 CliffordOddStep03
open CliffordOddStep18 CliffordOddStep19 OddVolume OddUpper

def generator (d j : Nat) (b : Bool) : BlockHD (2^d-1) :=
  if j < d then upperBlock (up d j b) else lowerBlock (top d b)

def generatedBy (d : Nat) (X : BlockHD (2^d-1)) : Prop :=
  ∃ (j : Nat), j < d+1 ∧ ∃ (b : Bool), X = generator d j b

theorem upper_gen {d j : Nat} (hj : j < d) (b : Bool) :
    generatedBy d (upperBlock (up d j b)) :=
  ⟨j, by omega, b, by simp [generator,hj]⟩

theorem lower_gen (d : Nat) (b : Bool) :
    generatedBy d (lowerBlock (top d b)) :=
  ⟨d, by omega, b, by simp [generator]⟩

theorem hgen {d : Nat} (hd : 2 ≤ d) (he : d%2 = 0)
    (X : BlockHD (2^d-1)) (h : generatedBy d X) :
    IsAdmissibleBlock (oddEps (d+1)) X := by
  obtain ⟨j,_,b,rfl⟩ := h
  unfold generator
  split
  next hj =>
    refine ⟨up_skew hj b, ?_, fun _ => matTrace_isSkew ?_⟩
    · intro r c; simp [upperBlock,matZero]
    · intro r c; simp [upperBlock,matZero]
  next =>
    exact ⟨by intro r c; simp [lowerBlock,matZero], top_sym he b,
      fun _ => top_trace hd b⟩

theorem hskew (d : Nat) :
    ∀ a b : Fin (2^d-1), a.val < b.val →
      InDyadicLie (oddEps (d+1)) (generatedBy d) (upperBlock (elemSkew a b)) :=
  all_skew (fun _ hj b => upper_gen hj b)

/-- The isolated mask is 2^d-1. The edge used for extraction joins 1 to 2^d-2. -/
theorem hseed {d : Nat} (hd : 2 ≤ d) (he : d%2 = 0) :
    ∃ s p : Fin (2^d-1), s ≠ p ∧
      InDyadicLie (oddEps (d+1)) (generatedBy d)
        (lowerBlock (elemD (oddEps (d+1)) s p)) := by
  have h4 : 4 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  let s : Fin (2^d-1) := ⟨2^d-2, by omega⟩
  let p : Fin (2^d-1) := ⟨0, by omega⟩
  let q : Fin (2^d-1) := ⟨2^d-3, by omega⟩
  have hsp : s ≠ p := by simp [s,p]; omega
  have hsq : s ≠ q := by simp [s,q]; omega
  have hpq : p ≠ q := by simp [p,q]; omega
  have hs : ∀ j, top d false s j = 0 := by
    intro j
    unfold top
    rw [ite_eq_right (by dsimp [s]; omega)]
  have hp : top d false p q = 1 ∨ top d false p q = -1 := by
    unfold top
    rw [ite_eq_left (by dsimp [p,q]; omega)]
    simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_one]
    unfold t
    unfold CliffordOddStep04.CliffordOddStep05.CliffordOddStep06.CliffordOddStep07.CliffordOddStep08.CliffordOddStep09.CliffordOddStep10.negOnePow
    split <;> simp
  exact ⟨s,p,hsp,OddSeed.seed_of_isolated (oddEps_is_unit _) (hskew d)
    hsp hsq hpq (top_sym he false) hs (top_diag hd false p) hp (.ofGen (lower_gen d false))⟩

theorem closure {d : Nat} (hd : 2 ≤ d) (he : d%2 = 0) (X : BlockHD (2^d-1)) :
    InDyadicLie (oddEps (d+1)) (generatedBy d) X ↔
      IsAdmissibleBlock (oddEps (d+1)) X := by
  obtain ⟨s,p,hsp,h⟩ := hseed hd he
  exact CliffordOddStep20b2.inDyadicLie_iff_isAdmissibleBlock (oddEps_is_unit _)
    (hgen hd he) (hskew d) hsp h X

theorem odd_closure {n : Nat} (hn : 3 ≤ n) (ho : n%2 = 1) (X : BlockHD (pairCount n)) :
    InDyadicLie (volumeEps n) (generatedBy (n-1)) X ↔
      IsAdmissibleBlock (volumeEps n) X := by
  rw [← oddEps_eq_volumeEps ho]
  have h := closure (d := n-1) (by omega) (by omega) X
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
  exact h

#print axioms odd_closure
end OddConcrete
