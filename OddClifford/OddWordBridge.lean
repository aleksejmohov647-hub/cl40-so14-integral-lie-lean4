import OddBlockGeneration

/-!
Part 2 of 2. Identification of the paired generators with the entries of
i times compressed left and right Clifford multiplication after the phase change.
Main result: OddTransfer.odd_word_closure. Target descriptions: split_image
and unitary_image. Exact integer arithmetic with exact halving where available.
These statements do not construct a LieEquiv over the real numbers.

Tested with Lean 4.37.1 and CliffordOdd_Blocks-v7.lean from
https://github.com/aleksejmohov647-hub/cl40-so14-integral-lie-lean4/tree/d2c5034c8958fe3986736e94d83a943d12bed519
-/

/-!
For n = d + 1, pair each retained mask with its complement.
The first sheet lists the nonempty masks below 2^d and the second
sheet lists their n-bit complements in the same order.
-/
namespace OddMasks

open CliffordOddStep16 CliffordOddStep19

def word (d : Nat) (b : Bool) (r : Fin (2 ^ d - 1)) : Nat :=
  if b then compMask (d + 1) (r.val + 1) else r.val + 1

@[simp] theorem word_false (d : Nat) (r : Fin (2 ^ d - 1)) :
    word d false r = r.val + 1 := rfl

theorem word_true (d : Nat) (r : Fin (2 ^ d - 1)) :
    word d true r = 2 ^ (d + 1) - 1 - (r.val + 1) := by
  have h : r.val + 1 < 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
  change compMask (d + 1) (r.val + 1) = _
  rw [← compMask_eq_bit h]
  rfl

/-- The excluded scalar and volume masks are precisely the two endpoints. -/
theorem bounds (d : Nat) (b : Bool) (r : Fin (2 ^ d - 1)) :
    1 ≤ word d b r ∧ word d b r ≤ 2 ^ (d + 1) - 2 := by
  cases b <;> simp only [word_false, word_true, Nat.pow_succ] <;> omega

theorem word_injective {d : Nat} {a b : Bool} {r c : Fin (2 ^ d - 1)}
    (h : word d a r = word d b c) : a = b ∧ r = c := by
  cases a <;> cases b <;> simp only [word_false, word_true, Nat.pow_succ] at h <;>
    first | exact ⟨rfl, Fin.ext (by omega)⟩ | omega

theorem word_range (d x : Nat) :
    (∃ (b : Bool) (r : Fin (2 ^ d - 1)), word d b r = x) ↔
      1 ≤ x ∧ x ≤ 2 ^ (d + 1) - 2 := by
  constructor
  · rintro ⟨b, r, rfl⟩
    exact bounds d b r
  · rw [Nat.pow_succ]
    intro h
    by_cases hlt : x < 2 ^ d
    · refine ⟨false, ⟨x - 1, by omega⟩, ?_⟩
      dsimp only [word_false]
      omega
    · refine ⟨true, ⟨2 ^ d * 2 - 2 - x, by omega⟩, ?_⟩
      simp only [word_true, Nat.pow_succ]
      omega

/-- A low toggle stays on its own sheet. A toggle to an endpoint has no row. -/
theorem flip_low {d j : Nat} (hj : j < d) (a b : Bool) (r c : Fin (2 ^ d - 1)) :
    word d a r = (word d b c ^^^ (2 ^ j)) ↔
      a = b ∧ r.val + 1 = ((c.val + 1) ^^^ (2 ^ j)) := by
  have hbit : 2 ^ j < 2 ^ d := Nat.pow_lt_pow_right (by decide) hj
  have h : ((c.val + 1) ^^^ (2 ^ j)) < 2 ^ d := Nat.xor_lt_two_pow (by omega) hbit
  have hc : ((c.val + 1) ^^^ (2 ^ j)) < 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
  have hflip : word d true c ^^^ (2 ^ j) =
      2 ^ (d + 1) - 1 - ((c.val + 1) ^^^ (2 ^ j)) := by
    change ((2 ^ (d + 1) - 1) ^^^ (c.val + 1)) ^^^ (2 ^ j) = _
    rw [Nat.xor_assoc]
    exact (compMask_eq_bit hc).symm
  cases a <;> cases b <;> try rw [hflip]
  all_goals simp [word_true, Nat.pow_succ] <;> omega

private theorem top_add {d x : Nat} (hx : x < 2 ^ d) : x ^^^ 2 ^ d = x + 2 ^ d := by
  rw [← Nat.or_two_pow_eq_add_of_lt hx]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases h : i = d
  · subst i
    simp [Nat.testBit_lt_two_pow hx]
  · simp [Ne.symm h]

/-- A top toggle changes sheets and complements the low d bits. -/
theorem flip_top (d : Nat) (a b : Bool) (r c : Fin (2 ^ d - 1)) :
    word d a r = (word d b c ^^^ (2 ^ d)) ↔
      a ≠ b ∧ r.val + 1 + (c.val + 1) = 2 ^ d - 1 := by
  have ha : word d false c ^^^ 2 ^ d = c.val + 1 + 2 ^ d :=
    top_add (x := c.val + 1) (by omega)
  have hb : word d true c ^^^ 2 ^ d = 2 ^ d - 1 - (c.val + 1) := by
    have he : word d true c = (2 ^ d - 1 - (c.val + 1)) ^^^ 2 ^ d := by
      rw [word_true, top_add (by omega), Nat.pow_succ]
      omega
    rw [he, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  cases a <;> cases b <;> (first | rw [ha] | rw [hb]) <;>
    simp [word_true, Nat.pow_succ] <;> omega

#print axioms word_range
#print axioms word_injective
#print axioms flip_low
#print axioms flip_top
end OddMasks

/-!
Sign comparison on the two halves of the punctured (d+1)-cube.
The first half uses the d low bits. The second uses the full
complements of these same masks, before the J-basis signs are applied.
-/
namespace OddFullSigns
open OddSigns CliffordOddStep16
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05.CliffordOddStep06.CliffordOddStep07.CliffordOddStep08.CliffordOddStep09.CliffordOddStep10

private theorem count_base {d x : Nat} (hx : x < 2 ^ d) :
    countBelow x (d+1) = countBelow x d := by
  simp [countBelow, Nat.testBit_lt_two_pow hx]

theorem count_comp {n k : Nat} (hk : k ≤ n) (x : Nat) :
    countBelow (compMask n x) k + countBelow x k = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := ih (by omega)
    rw [countBelow, countBelow, testBit_compMask (by omega)]
    cases x.testBit k <;> simp <;> omega

theorem left_base {d j x : Nat} (_hj : j < d) (hx : x < 2 ^ d) :
    left (d+1) j x = left d j x := by
  unfold left
  rw [count_base hx]

theorem right_base {d j x : Nat} (hj : j < d) (_hx : x < 2 ^ d) :
    right (d+1) j x = right d j x := by
  rw [right_eq (by omega), right_eq hj]

theorem left_comp {d j x : Nat} (hd : d % 2 = 0) (hj : j < d) (hx : x < 2 ^ d) :
    left (d+1) j (compMask (d+1) x) =
      (if j%2 = 0 then (-1 : Int) else 1) * left d j x := by
  have h := count_comp (Nat.le_refl (d+1)) x
  have h' := count_comp (n := d+1) (k := j) (by omega) x
  rw [count_base hx] at h
  unfold left cliffordLeftSign
  rw [← negOnePow_add, ← negOnePow_add]
  unfold negOnePow
  split <;> split <;> split <;> omega

theorem right_comp {d j x : Nat} (_hd : d % 2 = 0) (hj : j < d) (_hx : x < 2 ^ d) :
    right (d+1) j (compMask (d+1) x) =
      (if j%2 = 0 then (-1 : Int) else 1) * right d j x := by
  have h := count_comp (n := d+1) (k := j+1) (by omega) x
  rw [right_eq (by omega), right_eq hj]
  unfold negOnePow
  split <;> split <;> split <;> omega

theorem left_top {d x : Nat} (_hd : d % 2 = 0) (hx : x < 2 ^ d) :
    left (d+1) d x = 1 := by
  unfold left cliffordLeftSign
  rw [count_base hx, negOnePow_sq]

theorem right_top {d x : Nat} (_hd : d % 2 = 0) (hx : x < 2 ^ d) :
    right (d+1) d x = negOnePow (countBelow x d) := by
  rw [right_eq (by omega), count_base hx]

theorem left_top_comp {d x : Nat} (_hd : d % 2 = 0) (hx : x < 2 ^ d) :
    left (d+1) d (compMask (d+1) x) = -1 := by
  unfold left cliffordLeftSign
  rw [countBelow, testBit_compMask (by omega), Nat.testBit_lt_two_pow hx,
    ← negOnePow_add]
  simp only [Bool.not_false, ↓reduceIte]
  unfold negOnePow
  split <;> omega

theorem right_top_comp {d x : Nat} (hd : d % 2 = 0) (hx : x < 2 ^ d) :
    right (d+1) d (compMask (d+1) x) = -negOnePow (countBelow x d) := by
  have h := count_comp (Nat.le_refl (d+1)) x
  rw [count_base hx] at h
  rw [right_eq (by omega)]
  unfold negOnePow
  split <;> split <;> omega

end OddFullSigns

/-!
The diagonal phase change for i times left and right multiplication.
Use integer pairs (real part, imaginary part) for Gaussian integers.
The formula holds on the full cube, hence also for the submatrix obtained
by restricting both the input x and output y to retained masks.
-/
namespace OddPhase
open CliffordOddStep15
open CliffordOdd.CliffordOddStep01.CliffordOddStep02.CliffordOddStep03.CliffordOddStep04.CliffordOddStep05.CliffordOddStep06.CliffordOddStep07.CliffordOddStep08.CliffordOddStep09.CliffordOddStep10

def mul (u v : Int × Int) : Int × Int :=
  (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)

def conj (u : Int × Int) : Int × Int := (u.1, -u.2)

def phase (n x : Nat) : Int × Int :=
  if countBelow x n % 2 = 0 then (1, 0) else (0, 1)

theorem phase_unit (n x : Nat) : mul (phase n x) (conj (phase n x)) = (1, 0) := by
  unfold phase
  split <;> rfl

/-- The unscaled matrix entry. The flag b is true for right multiplication. -/
def entry (n j : Nat) (b : Bool) (y x : Nat) : Int :=
  if y = (x ^^^ (2^j)) then
    (if b then cliffordRightSign n j x else cliffordLeftSign j x)
  else 0

/-- The (y,x) entry after diagonal conjugation of i times the generator. -/
def phased (n j : Nat) (b : Bool) (y x : Nat) : Int × Int :=
  mul (mul (phase n y) (mul (0, 1) (entry n j b y x, 0))) (conj (phase n x))

private theorem flip_phase {n j : Nat} (hj : j < n) (x : Nat) :
    phase n (x ^^^ (2^j)) = if countBelow x n % 2 = 0 then (0, 1) else (1, 0) := by
  have h := countBelow_flipBit_gt (j := j) (mask := x) n hj
  rw [flipBit, Nat.one_shiftLeft] at h
  unfold phase
  cases hbit : x.testBit j <;> simp [hbit] at h <;> split <;> split <;> first | rfl | omega

theorem phase_rule {n j : Nat} (hj : j < n) (b : Bool) (y x : Nat) :
    phased n j b y x =
      ((if y = (x ^^^ (2^j)) then -(if b then OddSigns.right n j x else OddSigns.left n j x)
        else 0), (0 : Int)) := by
  by_cases h : y = (x ^^^ (2^j))
  · subst y
    unfold phased
    rw [flip_phase hj]
    by_cases p : countBelow x n % 2 = 0 <;> cases b <;>
      simp [entry, phase, mul, conj, OddSigns.left, OddSigns.right, negOnePow, p]
  · simp [phased, entry, mul, h]

end OddPhase

/-!
Comparison in every entry, including zero entries at both deleted words'
boundaries. The paired basis uses only signed permutations after the phase
change. The terminal theorem uses the compressed entry formula itself to
specify the generators, then appeals to OddConcrete.odd_closure.
-/
namespace OddTransfer
open CliffordOdd CliffordOddStep01 CliffordOddStep18 CliffordOddStep19
open OddMasks OddFullSigns OddVolume OddConcrete

def weight (d : Nat) (a : Bool) (r : Fin (2^d-1)) : Int :=
  if a then -t d (r.val+1) else 1

theorem weight_sq (d : Nat) (a : Bool) (r : Fin (2^d-1)) :
    weight d a r * weight d a r = 1 := by
  cases a <;> simp [weight, Int.neg_mul_neg, t_sq]

def slot {m : Nat} (a : Bool) (r : Fin m) : Fin (m+m) :=
  if a then ⟨m+r.val,by omega⟩ else ⟨r.val,by omega⟩

theorem slots {m : Nat} (i : Fin (m+m)) : ∃ a r, slot (m:=m) a r = i := by
  by_cases h : i.val < m
  · exact ⟨false, ⟨i.val,h⟩,rfl⟩
  · exact ⟨true, ⟨i.val-m,by omega⟩,Fin.ext (by simp [slot]; omega)⟩

def blockEntry {m : Nat} (ε : Int) (X : BlockHD m) (a b : Bool) (r c : Fin m) : Int :=
  if a = b then X.H r c else if a then X.D r c else ε * X.D r c

theorem blockEntry_eq {m : Nat} (ε : Int) (X : BlockHD m) (a b : Bool) (r c : Fin m) :
    blockEntry ε X a b r c = toFullBlock ε X (slot a r) (slot b c) := by
  have hr : ¬ m+r.val < m := by omega
  have hc : ¬ m+c.val < m := by omega
  cases a <;> cases b <;> simp [blockEntry, toFullBlock, slot, hr, hc]

/-- Real entries after U and the signed pairing, with the imaginary part retained
    so that its vanishing is part of the checked conclusion. -/
def paired (d j : Nat) (side a b : Bool) (r c : Fin (2^d-1)) : Int × Int :=
  let z := OddPhase.phased (d+1) j side (word d a r) (word d b c)
  let u := weight d a r * weight d b c
  (u*z.1, u*z.2)

private theorem cancel (t s : Int) (ht : t*t=1) (j : Nat) :
    (-((if j%2 = 0 then -1 else 1)*t)) * (-t) *
      (-((if j%2 = 0 then -1 else 1)*s)) = -s := by
  split <;> simp [Int.neg_mul,Int.mul_neg,ht]

private theorem low {d j : Nat} (he : d%2 = 0) (hj : j < d)
    (side a b : Bool) (r c : Fin (2^d-1)) :
    paired d j side a b r c =
      (blockEntry (oddEps (d+1)) (generator d j side) a b r c, 0) := by
  have hx : c.val+1 < 2^d := by omega
  unfold paired
  rw [OddPhase.phase_rule (by omega : j < d+1), generator, ite_eq_left hj]
  simp only [flip_low hj, blockEntry, upperBlock, matZero, OddUpper.up,
    OddBoundary.flipMat, Int.mul_zero, Prod.mk.injEq, and_true]
  by_cases h : r.val+1 = ((c.val+1) ^^^ (2^j))
  · cases a <;> cases b <;> simp [h,weight,word,left_base hj hx,right_base hj hx]
    cases side <;> simp only [flip_t hj, left_comp he hj hx, right_comp he hj hx,
      Bool.false_eq_true, ite_false, ite_true] <;> exact cancel _ _ (t_sq _ _) _
  · simp [h]

private theorem high {d : Nat} (he : d%2 = 0)
    (side a b : Bool) (r c : Fin (2^d-1)) :
    paired d d side a b r c =
      (blockEntry (oddEps (d+1)) (generator d d side) a b r c, 0) := by
  have hx : c.val+1 < 2^d := by omega
  unfold paired
  rw [OddPhase.phase_rule (by omega : d < d+1), generator, ite_eq_right (Nat.lt_irrefl d)]
  simp only [flip_top, blockEntry, lowerBlock, matZero, top,
    Int.mul_zero, Prod.mk.injEq, and_true]
  by_cases h : r.val+1 + (c.val+1) = 2^d-1
  · have ht := (complement he (by omega : r.val+1 < 2^d) h).1
    cases a <;> cases b <;> cases side <;>
      simp [h,weight,word,left_top he hx,right_top he hx,left_top_comp he hx,
        right_top_comp he hx,ht,parity,Int.mul_assoc,Int.neg_mul_neg]
  · simp [h]

theorem paired_eq {d j : Nat} (he : d%2 = 0) (hj : j < d+1)
    (side a b : Bool) (r c : Fin (2^d-1)) :
    paired d j side a b r c =
      (toFullBlock (oddEps (d+1)) (generator d j side) (slot a r) (slot b c), 0) := by
  rw [← blockEntry_eq]
  by_cases h : j < d
  · exact low he h side a b r c
  · have : j = d := by omega
    subst j
    exact high he side a b r c

/-- Input family expressed solely by the word action after the phase change
    and signed reindexing. All labels 0 ≤ j < n and both sides are included. -/
def fromWords (n : Nat) (X : BlockHD (pairCount n)) : Prop :=
  ∃ (j : Nat), j < n ∧ ∃ (side : Bool), ∀ a b r c,
    paired (n-1) j side a b r c =
      (toFullBlock (volumeEps n) X (slot a r) (slot b c), 0)

private theorem full_injective {m : Nat} {ε : Int} {X Y : BlockHD m}
    (h : ∀ a b (r c : Fin m),
      toFullBlock ε X (slot a r) (slot b c) = toFullBlock ε Y (slot a r) (slot b c)) :
    X = Y := by
  simp only [← blockEntry_eq] at h
  have hh : X.H = Y.H := funext (fun r => funext (fun c => h false false r c))
  have dd : X.D = Y.D := funext (fun r => funext (fun c => h true false r c))
  cases X; cases Y; simp_all

theorem words_eq {n : Nat} (hn : 3 ≤ n) (ho : n%2 = 1) :
    fromWords n = generatedBy (n-1) := by
  have hi : n-1+1 = n := by omega
  have he : oddEps (n-1+1) = volumeEps n := by rw [hi, oddEps_eq_volumeEps ho]
  apply funext
  intro X
  apply propext
  constructor
  · rintro ⟨j,hj,b,h⟩
    refine ⟨j,by omega,b,?_⟩
    apply full_injective (ε := volumeEps n)
    intro a u r c
    have hg := paired_eq (d := n-1) (by omega) (by omega : j < n-1+1) b a u r c
    rw [he] at hg
    exact (Prod.mk.inj ((h a u r c).symm.trans hg)).1
  · rintro ⟨j,hj,b,rfl⟩
    refine ⟨j,by omega,b,?_⟩
    intro a u r c
    rw [← he]
    exact paired_eq (by omega) hj b a u r c

/-- Odd-dimensional Euclidean theorem in the dyadic closure model.
    X is an integral block. The rule InDyadicLie.half permits exact halving.
    There are no assumptions about generation, signs, or basis elements. -/
theorem odd_word_closure {n : Nat} (hn : 3 ≤ n) (ho : n%2 = 1)
    (X : BlockHD (pairCount n)) :
    CliffordOddStep02.CliffordOddStep03.InDyadicLie (volumeEps n) (fromWords n) X ↔
      IsAdmissibleBlock (volumeEps n) X := by
  rw [words_eq hn ho]
  exact odd_closure hn ho X

open CliffordOddStep02 CliffordOddStep03

/-- In the split case the integer image has a parity constraint. Doubling a
    target pair removes it. No surjectivity over the integers is presumed. -/
theorem split_image {n : Nat} (hn : 3 ≤ n) (h3 : n%4 = 3)
    (U V : Mat (pairCount n)) :
    (IsSkew U ∧ IsSkew V) ↔
      ∃ X, InDyadicLie (volumeEps n) (fromWords n) X ∧
        (∀ r c, phiPlus X r c = 2 * U r c) ∧ (∀ r c, phiMinus X r c = 2 * V r c) := by
  have ho : n%2 = 1 := by omega
  constructor
  · rintro ⟨hu,hv⟩
    refine ⟨⟨matAdd U V,matSub U V⟩, ?_, phi_scaled_inv U V⟩
    rw [odd_word_closure hn ho, volumeEps_mod4_three n h3]
    refine ⟨?_,?_,by intro h; omega⟩ <;> intro r c <;>
      simp only [matAdd,matSub,hu r c,hv r c,Int.one_mul] <;> omega
  · rintro ⟨X,hX,hp,hm⟩
    rw [odd_word_closure hn ho, volumeEps_mod4_three n h3] at hX
    constructor <;> intro r c <;>
      have hh := hX.1 r c <;> have hd := hX.2.1 r c <;>
      have a := hp r c <;> have b := hp c r <;>
      have f := hm r c <;> have g := hm c r <;>
      simp only [phiPlus,phiMinus,matAdd,matSub,Int.one_mul] at a b f g hd <;> omega

/-- In the unitary case the image consists of precisely the traceless
    skew-Hermitian matrices with Gaussian integer entries. -/
theorem unitary_image {n : Nat} (hn : 3 ≤ n) (h1 : n%4 = 1)
    (Z : ComplexMat (pairCount n)) :
    (IsSkewHermitian Z ∧ IsTracelessComplex Z) ↔
      ∃ X, InDyadicLie (volumeEps n) (fromWords n) X ∧ psiSU X = Z := by
  have ho : n%2 = 1 := by omega
  constructor
  · rintro ⟨hs,ht⟩
    obtain ⟨X,hH,hD,htr,hz⟩ := (psiSU_bijective (m:=pairCount n)).2 Z hs ht
    refine ⟨X, ?_, hz⟩
    rw [odd_word_closure hn ho, volumeEps_mod4_one n h1]
    exact ⟨hH,hD,fun _ => htr⟩
  · rintro ⟨X,hX,rfl⟩
    rw [odd_word_closure hn ho, volumeEps_mod4_one n h1] at hX
    exact psiSU_mem_su hX.1 hX.2.1 (hX.2.2 rfl)

#print axioms paired_eq
#print axioms odd_word_closure
#print axioms split_image
#print axioms unitary_image
end OddTransfer
