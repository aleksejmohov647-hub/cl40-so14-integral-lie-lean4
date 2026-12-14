/-
  Kritov_12d_TwoF013NotInL5.lean
  Micro-module 4a (Pure Lean 4):
  Exact 14D compressed Cl(4,0) generator squares (with 2 truncated boundary channels 0 and 15)
  and Invariant9 verification for all 8 generators A0..A3, B0..B3.
-/

namespace Cl40GenCheck

abbrev Idx := Fin 14
abbrev Mat14 := Idx → Idx → Int

def compressedNegId (j : Fin 4) : Mat14 := fun i k =>
  let bc := i.val + 1
  let bj := 1 <<< j.val
  if i = k then
    if bc == bj || bc == (15 ^^^ bj) then 0 else -1
  else 0

def i0 : Idx := ⟨0, by decide⟩
def i1 : Idx := ⟨1, by decide⟩
def i2 : Idx := ⟨2, by decide⟩
def i3 : Idx := ⟨3, by decide⟩
def i4 : Idx := ⟨4, by decide⟩
def i5 : Idx := ⟨5, by decide⟩
def i6 : Idx := ⟨6, by decide⟩
def i7 : Idx := ⟨7, by decide⟩
def i8 : Idx := ⟨8, by decide⟩
def i9 : Idx := ⟨9, by decide⟩
def i10 : Idx := ⟨10, by decide⟩
def i11 : Idx := ⟨11, by decide⟩
def i12 : Idx := ⟨12, by decide⟩
def i13 : Idx := ⟨13, by decide⟩

def sum14 (f : Idx → Int) : Int :=
  f i0 + f i1 + f i2 + f i3 + f i4 + f i5 + f i6 +
  f i7 + f i8 + f i9 + f i10 + f i11 + f i12 + f i13

def matMul (X Y : Mat14) : Mat14 := fun i j => sum14 (fun k => X i k * Y k j)
def compIdx (u : Idx) : Idx := ⟨13 - u.val, by omega⟩

def tau (X : Mat14) : Int :=
  X i0 i13 + X i1 i12 + X i2 i11 + X i3 i10 + X i4 i9 + X i5 i8 + X i6 i7

def Invariant9 (X : Mat14) : Prop :=
  (∀ i j, X i j = - X j i) ∧
  (∀ u v, (X u v - X (compIdx u) (compIdx v)) % 2 = 0) ∧
  (∀ u, X u (compIdx u) % 2 = 0) ∧
  (tau X % 4 = 0)

def all14 (p : Idx → Bool) : Bool :=
  p i0 && p i1 && p i2 && p i3 && p i4 && p i5 && p i6 &&
  p i7 && p i8 && p i9 && p i10 && p i11 && p i12 && p i13

theorem forall_fin14 {p : Idx → Bool} (h : all14 p = true) : ∀ i : Idx, p i = true := by
  simp only [all14, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩
  intro ⟨k, _⟩
  match k with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => exact h5
  | 6 => exact h6
  | 7 => exact h7
  | 8 => exact h8
  | 9 => exact h9
  | 10 => exact h10
  | 11 => exact h11
  | 12 => exact h12
  | 13 => exact h13

def matEqBool (X Y : Mat14) : Bool :=
  all14 (fun i => all14 (fun j => X i j == Y i j))

theorem mat_ext {X Y : Mat14} (h : matEqBool X Y = true) : ∀ i j, X i j = Y i j := by
  intro i j
  simpa [beq_iff_eq] using forall_fin14 (forall_fin14 h i) j

def checkInv9 (X : Mat14) : Bool :=
  all14 (fun i => all14 (fun j => X i j == - X j i)) &&
  all14 (fun u => all14 (fun v => (X u v - X (compIdx u) (compIdx v)) % 2 == 0)) &&
  all14 (fun u => X u (compIdx u) % 2 == 0) &&
  (tau X % 4 == 0)

theorem inv9_of_check {X : Mat14} (h : checkInv9 X = true) : Invariant9 X := by
  simp only [checkInv9, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  refine ⟨fun i j => by simpa [beq_iff_eq] using forall_fin14 (forall_fin14 h1 i) j,
          fun u v => by simpa [beq_iff_eq] using forall_fin14 (forall_fin14 h2 u) v,
          fun u => by simpa [beq_iff_eq] using forall_fin14 h3 u, h4⟩

def popcount4 (m : Nat) : Nat :=
  (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) + ((m >>> 3) &&& 1)

def clSign (a b : Nat) : Int :=
  let swaps := ((b &&& 1) * popcount4 (a >>> 1)) +
    (((b >>> 1) &&& 1) * popcount4 (a >>> 2)) + (((b >>> 2) &&& 1) * popcount4 (a >>> 3))
  if swaps % 2 == 0 then 1 else -1

def phaseFactor (mc : Nat) : Int := if popcount4 mc % 2 == 1 then 1 else -1

def genA (j : Fin 4) : Mat14 := fun r c =>
  let bc := c.val + 1
  let br := r.val + 1
  let bj := 1 <<< j.val
  if (bj ^^^ bc) == br then phaseFactor bc * clSign bj bc else 0

def genB (j : Fin 4) : Mat14 := fun r c =>
  let bc := c.val + 1
  let br := r.val + 1
  let bj := 1 <<< j.val
  if (bc ^^^ bj) == br then phaseFactor bc * clSign bc bj else 0

def j0 : Fin 4 := ⟨0, by decide⟩
def j1 : Fin 4 := ⟨1, by decide⟩
def j2 : Fin 4 := ⟨2, by decide⟩
def j3 : Fin 4 := ⟨3, by decide⟩

def A0 := genA j0
def A1 := genA j1
def A2 := genA j2
def A3 := genA j3
def B0 := genB j0
def B1 := genB j1
def B2 := genB j2
def B3 := genB j3

theorem cl_A_sq :
    (∀ i j, matMul A0 A0 i j = compressedNegId j0 i j) ∧
    (∀ i j, matMul A1 A1 i j = compressedNegId j1 i j) ∧
    (∀ i j, matMul A2 A2 i j = compressedNegId j2 i j) ∧
    (∀ i j, matMul A3 A3 i j = compressedNegId j3 i j) :=
  ⟨mat_ext (by decide +kernel), mat_ext (by decide +kernel),
   mat_ext (by decide +kernel), mat_ext (by decide +kernel)⟩

theorem cl_B_sq :
    (∀ i j, matMul B0 B0 i j = compressedNegId j0 i j) ∧
    (∀ i j, matMul B1 B1 i j = compressedNegId j1 i j) ∧
    (∀ i j, matMul B2 B2 i j = compressedNegId j2 i j) ∧
    (∀ i j, matMul B3 B3 i j = compressedNegId j3 i j) :=
  ⟨mat_ext (by decide +kernel), mat_ext (by decide +kernel),
   mat_ext (by decide +kernel), mat_ext (by decide +kernel)⟩

theorem inv9_gens : Invariant9 A0 ∧ Invariant9 A1 ∧ Invariant9 A2 ∧ Invariant9 A3 ∧
    Invariant9 B0 ∧ Invariant9 B1 ∧ Invariant9 B2 ∧ Invariant9 B3 :=
  ⟨inv9_of_check (by decide +kernel), inv9_of_check (by decide +kernel),
   inv9_of_check (by decide +kernel), inv9_of_check (by decide +kernel),
   inv9_of_check (by decide +kernel), inv9_of_check (by decide +kernel),
   inv9_of_check (by decide +kernel), inv9_of_check (by decide +kernel)⟩
/-! ### Part 4b-1: Basic operations & linear preservation of Invariant9 -/

def matAdd (X Y : Mat14) : Mat14 := fun i j => X i j + Y i j
def matSub (X Y : Mat14) : Mat14 := fun i j => X i j - Y i j
def matSmul (c : Int) (X : Mat14) : Mat14 := fun i j => c * X i j
def matComm (X Y : Mat14) : Mat14 := matSub (matMul X Y) (matMul Y X)

def F013 : Mat14 := fun r c =>
  if r.val == 0 && c.val == 13 then 1
  else if r.val == 13 && c.val == 0 then -1
  else 0

theorem compIdx_compIdx (u : Idx) : compIdx (compIdx u) = u := by
  ext; simp [compIdx]; omega

theorem inv9_add {X Y : Mat14} (hX : Invariant9 X) (hY : Invariant9 Y) :
    Invariant9 (matAdd X Y) := by
  rcases hX with ⟨hX1, hX2, hX3, hX4⟩
  rcases hY with ⟨hY1, hY2, hY3, hY4⟩
  refine ⟨fun i j => by have := hX1 i j; have := hY1 i j; simp [matAdd]; omega,
          fun u v => by have := hX2 u v; have := hY2 u v; simp [matAdd]; omega,
          fun u => by have := hX3 u; have := hY3 u; simp [matAdd]; omega,
          ?_⟩
  simp only [tau, matAdd] at hX4 hY4 ⊢; omega

theorem inv9_sub {X Y : Mat14} (hX : Invariant9 X) (hY : Invariant9 Y) :
    Invariant9 (matSub X Y) := by
  rcases hX with ⟨hX1, hX2, hX3, hX4⟩
  rcases hY with ⟨hY1, hY2, hY3, hY4⟩
  refine ⟨fun i j => by have := hX1 i j; have := hY1 i j; simp [matSub]; omega,
          fun u v => by have := hX2 u v; have := hY2 u v; simp [matSub]; omega,
          fun u => by have := hX3 u; have := hY3 u; simp [matSub]; omega,
          ?_⟩
  simp only [tau, matSub] at hX4 hY4 ⊢; omega

theorem mul_emod_eq_zero (c x m : Int) (h : x % m = 0) : (c * x) % m = 0 := by
  rcases Int.dvd_iff_emod_eq_zero.mpr h with ⟨k, hk⟩
  apply Int.dvd_iff_emod_eq_zero.mp
  refine ⟨c * k, ?_⟩
  rw [hk, Int.mul_left_comm]

theorem inv9_smul (c : Int) {X : Mat14} (hX : Invariant9 X) :
    Invariant9 (matSmul c X) := by
  rcases hX with ⟨hX1, hX2, hX3, hX4⟩
  refine ⟨fun i j => by
            have h1 := hX1 i j
            simp only [matSmul]
            rw [h1, Int.mul_neg],
          fun u v => by
            simp only [matSmul, ← Int.mul_sub]
            exact mul_emod_eq_zero c _ 2 (hX2 u v),
          fun u => by
            simp only [matSmul]
            exact mul_emod_eq_zero c _ 2 (hX3 u),
          ?_⟩
  have hsum : tau (matSmul c X) = c * tau X := by
    simp only [tau, matSmul, ← Int.mul_add]
  rw [hsum]
  exact mul_emod_eq_zero c _ 4 hX4

/-! ### Part 4b-2: 2 * F013 fails Invariant9 & skew-symmetry of Lie bracket -/

theorem two_F013_not_inv9 : ¬ Invariant9 (matSmul 2 F013) := by
  intro ⟨_, _, _, htau⟩
  revert htau
  decide

theorem matComm_skew (X Y : Mat14)
    (hX : ∀ i j, X i j = -X j i) (hY : ∀ i j, Y i j = -Y j i) :
    ∀ i j, matComm X Y i j = -matComm X Y j i := by
  intro i j
  simp only [matComm, matSub, matMul, sum14]
  have hterm : ∀ k : Idx,
      X i k * Y k j - Y i k * X k j = -(X j k * Y k i - Y j k * X k i) := by
    intro k
    rw [hX i k, hY k j, hY i k, hX k j]
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [Int.mul_comm (X k i) (Y j k), Int.mul_comm (Y k i) (X j k)]
    omega
  have h0 := hterm i0; have h1 := hterm i1; have h2 := hterm i2; have h3 := hterm i3
  have h4 := hterm i4; have h5 := hterm i5; have h6 := hterm i6; have h7 := hterm i7
  have h8 := hterm i8; have h9 := hterm i9; have h10 := hterm i10; have h11 := hterm i11
  have h12 := hterm i12; have h13 := hterm i13
  omega

theorem matMul_compIdx_symm (X Y : Mat14)
    (hX2 : ∀ u v, (X u v - X (compIdx u) (compIdx v)) % 2 = 0)
    (hY2 : ∀ u v, (Y u v - Y (compIdx u) (compIdx v)) % 2 = 0)
    (u v : Idx) :
    (matMul X Y u v - matMul X Y (compIdx u) (compIdx v)) % 2 = 0 := by
  simp only [matMul, sum14]
  have hterm : ∀ k : Idx,
      (X u k * Y k v - X (compIdx u) (compIdx k) * Y (compIdx k) (compIdx v)) % 2 = 0 := by
    intro k
    have hx := hX2 u k
    have hy := hY2 k v
    have hsplit : X u k * Y k v - X (compIdx u) (compIdx k) * Y (compIdx k) (compIdx v) =
        (X u k - X (compIdx u) (compIdx k)) * Y k v +
        X (compIdx u) (compIdx k) * (Y k v - Y (compIdx k) (compIdx v)) := by
      rw [Int.sub_mul, Int.mul_sub]
      omega
    rw [hsplit]
    have h1 : ((X u k - X (compIdx u) (compIdx k)) * Y k v) % 2 = 0 := by
      rw [Int.mul_comm]
      exact mul_emod_eq_zero _ _ 2 hx
    have h2 : (X (compIdx u) (compIdx k) * (Y k v - Y (compIdx k) (compIdx v))) % 2 = 0 :=
      mul_emod_eq_zero _ _ 2 hy
    omega
  let f : Idx → Int := fun k => X (compIdx u) k * Y k (compIdx v)
  let ind : Idx → Idx → Int := fun x y => if x = y then 1 else 0
  have hind_comp : ∀ x k : Idx, ind x (compIdx k) = ind (compIdx x) k := by
    intro x k
    dsimp only [ind]
    split
    · next h =>
      have h2 : compIdx x = k := by rw [h, compIdx_compIdx]
      split
      · rfl
      · next hne => exact False.elim (hne h2)
    · next hne =>
      split
      · next h2 =>
        apply False.elim
        apply hne
        rw [← h2, compIdx_compIdx]
      · rfl
  have hind_sum : ∀ y : Idx,
      ind i0 y + ind i1 y + ind i2 y + ind i3 y + ind i4 y + ind i5 y + ind i6 y +
      ind i7 y + ind i8 y + ind i9 y + ind i10 y + ind i11 y + ind i12 y + ind i13 y = 1 := by
    intro y
    cases y <;> decide
  have hcol : ∀ x : Idx,
      ind x (compIdx i0) + ind x (compIdx i1) + ind x (compIdx i2) + ind x (compIdx i3) +
      ind x (compIdx i4) + ind x (compIdx i5) + ind x (compIdx i6) + ind x (compIdx i7) +
      ind x (compIdx i8) + ind x (compIdx i9) + ind x (compIdx i10) + ind x (compIdx i11) +
      ind x (compIdx i12) + ind x (compIdx i13) = 1 := by
    intro x
    simp only [hind_comp]
    exact hind_sum (compIdx x)
  have hf_expand : ∀ k : Idx,
      f k =
      f i0 * ind i0 k + f i1 * ind i1 k + f i2 * ind i2 k + f i3 * ind i3 k +
      f i4 * ind i4 k + f i5 * ind i5 k + f i6 * ind i6 k + f i7 * ind i7 k +
      f i8 * ind i8 k + f i9 * ind i9 k + f i10 * ind i10 k + f i11 * ind i11 k +
      f i12 * ind i12 k + f i13 * ind i13 k := by
    intro k
    have hi : ∀ a b : Idx, ind a b = (if a = b then 1 else 0) := fun _ _ => rfl
    rw [hi i0 k, hi i1 k, hi i2 k, hi i3 k, hi i4 k, hi i5 k, hi i6 k,
        hi i7 k, hi i8 k, hi i9 k, hi i10 k, hi i11 k, hi i12 k, hi i13 k]
    cases k <;> simp only [reduceCtorEq, ↓reduceIte, Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add]
  have hfactor : ∀ (a c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 : Int),
      c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 = 1 →
      a * c0 + a * c1 + a * c2 + a * c3 + a * c4 + a * c5 + a * c6 +
      a * c7 + a * c8 + a * c9 + a * c10 + a * c11 + a * c12 + a * c13 = a := by
    intro a c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 hc
    have hd : a * (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13) =
        a * c0 + a * c1 + a * c2 + a * c3 + a * c4 + a * c5 + a * c6 +
        a * c7 + a * c8 + a * c9 + a * c10 + a * c11 + a * c12 + a * c13 := by
      simp only [Int.mul_add]
    rw [← hd, hc, Int.mul_one]
  have hf0 := hf_expand (compIdx i0); have hf1 := hf_expand (compIdx i1)
  have hf2 := hf_expand (compIdx i2); have hf3 := hf_expand (compIdx i3)
  have hf4 := hf_expand (compIdx i4); have hf5 := hf_expand (compIdx i5)
  have hf6 := hf_expand (compIdx i6); have hf7 := hf_expand (compIdx i7)
  have hf8 := hf_expand (compIdx i8); have hf9 := hf_expand (compIdx i9)
  have hf10 := hf_expand (compIdx i10); have hf11 := hf_expand (compIdx i11)
  have hf12 := hf_expand (compIdx i12); have hf13 := hf_expand (compIdx i13)
  have hs0 := hfactor (f i0) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hcol i0)
  have hs1 := hfactor (f i1) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hcol i1)
  have hs2 := hfactor (f i2) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hcol i2)
  have hs3 := hfactor (f i3) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hcol i3)
  have hs4 := hfactor (f i4) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hcol i4)
  have hs5 := hfactor (f i5) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hcol i5)
  have hs6 := hfactor (f i6) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hcol i6)
  have hs7 := hfactor (f i7) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hcol i7)
  have hs8 := hfactor (f i8) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hcol i8)
  have hs9 := hfactor (f i9) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hcol i9)
  have hs10 := hfactor (f i10) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hcol i10)
  have hs11 := hfactor (f i11) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hcol i11)
  have hs12 := hfactor (f i12) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hcol i12)
  have hs13 := hfactor (f i13) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hcol i13)
  have hsum2 :
      f i0 + f i1 + f i2 + f i3 + f i4 + f i5 + f i6 +
      f i7 + f i8 + f i9 + f i10 + f i11 + f i12 + f i13 =
      f (compIdx i0) + f (compIdx i1) + f (compIdx i2) + f (compIdx i3) +
      f (compIdx i4) + f (compIdx i5) + f (compIdx i6) + f (compIdx i7) +
      f (compIdx i8) + f (compIdx i9) + f (compIdx i10) + f (compIdx i11) +
      f (compIdx i12) + f (compIdx i13) := by
    omega
  change (X u i0 * Y i0 v + X u i1 * Y i1 v + X u i2 * Y i2 v + X u i3 * Y i3 v +
      X u i4 * Y i4 v + X u i5 * Y i5 v + X u i6 * Y i6 v + X u i7 * Y i7 v +
      X u i8 * Y i8 v + X u i9 * Y i9 v + X u i10 * Y i10 v + X u i11 * Y i11 v +
      X u i12 * Y i12 v + X u i13 * Y i13 v -
      (f i0 + f i1 + f i2 + f i3 + f i4 + f i5 + f i6 +
       f i7 + f i8 + f i9 + f i10 + f i11 + f i12 + f i13)) % 2 = 0
  rw [hsum2]
  dsimp only [f]
  have h0 := hterm i0; have h1 := hterm i1; have h2 := hterm i2; have h3 := hterm i3
  have h4 := hterm i4; have h5 := hterm i5; have h6 := hterm i6; have h7 := hterm i7
  have h8 := hterm i8; have h9 := hterm i9; have h10 := hterm i10; have h11 := hterm i11
  have h12 := hterm i12; have h13 := hterm i13
  omega

end Cl40GenCheck
