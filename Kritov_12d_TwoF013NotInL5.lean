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
  have hc0 : compIdx i0 = i13 := by decide
  have hc1 : compIdx i1 = i12 := by decide
  have hc2 : compIdx i2 = i11 := by decide
  have hc3 : compIdx i3 = i10 := by decide
  have hc4 : compIdx i4 = i9 := by decide
  have hc5 : compIdx i5 = i8 := by decide
  have hc6 : compIdx i6 = i7 := by decide
  have hc7 : compIdx i7 = i6 := by decide
  have hc8 : compIdx i8 = i5 := by decide
  have hc9 : compIdx i9 = i4 := by decide
  have hc10 : compIdx i10 = i3 := by decide
  have hc11 : compIdx i11 = i2 := by decide
  have hc12 : compIdx i12 = i1 := by decide
  have hc13 : compIdx i13 = i0 := by decide
  have h0 := hterm i0; have h1 := hterm i1; have h2 := hterm i2; have h3 := hterm i3
  have h4 := hterm i4; have h5 := hterm i5; have h6 := hterm i6; have h7 := hterm i7
  have h8 := hterm i8; have h9 := hterm i9; have h10 := hterm i10; have h11 := hterm i11
  have h12 := hterm i12; have h13 := hterm i13
  rw [hc0] at h0; rw [hc1] at h1; rw [hc2] at h2; rw [hc3] at h3
  rw [hc4] at h4; rw [hc5] at h5; rw [hc6] at h6; rw [hc7] at h7
  rw [hc8] at h8; rw [hc9] at h9; rw [hc10] at h10; rw [hc11] at h11
  rw [hc12] at h12; rw [hc13] at h13
  omega
/-! ### Part 4b-3A-1: Symmetrized mod-4 cancellation lemmas (Part 1) -/

private theorem comm_diag_pair_mod4 {X Y : Mat14}
    (hX1 : ∀ u v : Idx, X u v = -X v u)
    (hY1 : ∀ u v : Idx, Y u v = -Y v u)
    (u : Idx) :
    ((X u u * Y u (compIdx u) - Y u u * X u (compIdx u)) +
     (X u (compIdx u) * Y (compIdx u) (compIdx u) -
      Y u (compIdx u) * X (compIdx u) (compIdx u))) % 4 = 0 := by
  have hx0 : X u u = 0 := by have := hX1 u u; omega
  have hy0 : Y u u = 0 := by have := hY1 u u; omega
  have hxc0 : X (compIdx u) (compIdx u) = 0 := by
    have := hX1 (compIdx u) (compIdx u); omega
  have hyc0 : Y (compIdx u) (compIdx u) = 0 := by
    have := hY1 (compIdx u) (compIdx u); omega
  rw [hx0, hy0, hxc0, hyc0]
  simp

private theorem comm_quad_mod4 {X Y : Mat14}
    (hX1 : ∀ u v : Idx, X u v = -X v u)
    (hY1 : ∀ u v : Idx, Y u v = -Y v u)
    (hX2 : ∀ u v : Idx, (X u v - X (compIdx u) (compIdx v)) % 2 = 0)
    (hY2 : ∀ u v : Idx, (Y u v - Y (compIdx u) (compIdx v)) % 2 = 0)
    (u k : Idx) :
    (((X u k * Y k (compIdx u) - Y u k * X k (compIdx u)) +
      (X u (compIdx k) * Y (compIdx k) (compIdx u) -
       Y u (compIdx k) * X (compIdx k) (compIdx u))) +
     ((X k u * Y u (compIdx k) - Y k u * X u (compIdx k)) +
      (X k (compIdx u) * Y (compIdx u) (compIdx k) -
       Y k (compIdx u) * X (compIdx u) (compIdx k)))) % 4 = 0 := by
  let c1 := X u k
  let d1 := Y u k
  let c2 := X k (compIdx u)
  let d2 := Y k (compIdx u)
  let dx1 := (c1 - X (compIdx u) (compIdx k)) / 2
  let dy1 := (d1 - Y (compIdx u) (compIdx k)) / 2
  let dx2 := (c2 - X (compIdx k) u) / 2
  let dy2 := (d2 - Y (compIdx k) u) / 2
  have hx2_1 : (c1 - X (compIdx u) (compIdx k)) % 2 = 0 := hX2 u k
  have hy2_1 : (d1 - Y (compIdx u) (compIdx k)) % 2 = 0 := hY2 u k
  have hx2_2 : (c2 - X (compIdx k) u) % 2 = 0 := by
    have h := hX2 k (compIdx u); rw [compIdx_compIdx u] at h; exact h
  have hy2_2 : (d2 - Y (compIdx k) u) % 2 = 0 := by
    have h := hY2 k (compIdx u); rw [compIdx_compIdx u] at h; exact h
  have hX_cuck : X (compIdx u) (compIdx k) = c1 - 2 * dx1 := by omega
  have hY_cuck : Y (compIdx u) (compIdx k) = d1 - 2 * dy1 := by omega
  have hX_cku : X (compIdx k) u = c2 - 2 * dx2 := by omega
  have hY_cku : Y (compIdx k) u = d2 - 2 * dy2 := by omega
  have hX_ckcu : X (compIdx k) (compIdx u) = -(c1 - 2 * dx1) := by
    rw [hX1 (compIdx k) (compIdx u), hX_cuck]
  have hY_ckcu : Y (compIdx k) (compIdx u) = -(d1 - 2 * dy1) := by
    rw [hY1 (compIdx k) (compIdx u), hY_cuck]
  have hX_uck : X u (compIdx k) = -(c2 - 2 * dx2) := by
    rw [hX1 u (compIdx k), hX_cku]
  have hY_uck : Y u (compIdx k) = -(d2 - 2 * dy2) := by
    rw [hY1 u (compIdx k), hY_cku]
  have hX_ku : X k u = -c1 := hX1 k u
  have hY_ku : Y k u = -d1 := hY1 k u
  have hX_uk : X u k = c1 := rfl
  have hY_uk : Y u k = d1 := rfl
  have hX_kcu : X k (compIdx u) = c2 := rfl
  have hY_kcu : Y k (compIdx u) = d2 := rfl
  have hid :
      (((X u k * Y k (compIdx u) - Y u k * X k (compIdx u)) +
        (X u (compIdx k) * Y (compIdx k) (compIdx u) -
         Y u (compIdx k) * X (compIdx k) (compIdx u))) +
       ((X k u * Y u (compIdx k) - Y k u * X u (compIdx k)) +
        (X k (compIdx u) * Y (compIdx u) (compIdx k) -
         Y k (compIdx u) * X (compIdx u) (compIdx k)))) =
      4 * (d2 * dx1 - c2 * dy1 + dx2 * dy1 - dy2 * dx1) := by
    rw [hX_cuck, hY_cuck, hX_ckcu, hY_ckcu,
        hX_uck, hY_uck, hX_ku, hY_ku, hX_uk, hY_uk, hX_kcu, hY_kcu]
    have h2r : ∀ x y : Int, x * (2 * y) = 2 * (y * x) := fun x y => by
      rw [← Int.mul_assoc, Int.mul_comm x 2, Int.mul_assoc, Int.mul_comm x y]
    have h2e : ∀ x y : Int, x * (y * 2) = 2 * (x * y) := fun x y => by
      rw [Int.mul_comm y 2, ← Int.mul_assoc, Int.mul_comm x 2, Int.mul_assoc]
    have m1 : c1 * d2 = d2 * c1 := Int.mul_comm _ _
    have m2 : c2 * d1 = d1 * c2 := Int.mul_comm _ _
    have m5 : c2 * dy1 = dy1 * c2 := Int.mul_comm _ _
    have m6 : d2 * dx1 = dx1 * d2 := Int.mul_comm _ _
    have m7 : dx2 * dy1 = dy1 * dx2 := Int.mul_comm _ _
    have m8 : dy2 * dx1 = dx1 * dy2 := Int.mul_comm _ _
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.neg_mul, Int.mul_neg,
               Int.mul_assoc, h2r, h2e, m1, m2, m5, m6, m7, m8]
    omega

  rw [hid]
  exact Int.mul_emod_right 4 _

/-! ### Part 4b-3B: Commutator invariance of Invariant9 & main theorem two_F013_not_in_L5 -/

private theorem sum14_sub (f g : Idx → Int) :
    sum14 (fun k => f k - g k) = sum14 f - sum14 g := by
  simp only [sum14]; omega

private theorem sum14_comm_symm (X Y : Mat14)
    (hX1 : ∀ i j, X i j = - X j i)
    (hY1 : ∀ i j, Y i j = - Y j i)
    (u v : Idx) :
    matComm X Y u v = - matComm X Y v u := by
  simp only [matComm, matSub, matMul]
  have h1 : sum14 (fun k => X u k * Y k v) = sum14 (fun k => Y v k * X k u) := by
    simp only [sum14]
    have e : ∀ k : Idx, X u k * Y k v = Y v k * X k u := fun k => by
      rw [hX1 u k, hY1 k v, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_comm]
    simp only [e]
  have h2 : sum14 (fun k => Y u k * X k v) = sum14 (fun k => X v k * Y k u) := by
    simp only [sum14]
    have e : ∀ k : Idx, Y u k * X k v = X v k * Y k u := fun k => by
      rw [hY1 u k, hX1 k v, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_comm]
    simp only [e]
  rw [h1, h2]; omega

private theorem sum14_pair_mod2 (f : Idx → Int)
    (hp : ∀ k : Idx, (f k - f (compIdx k)) % 2 = 0) :
    sum14 f % 2 = 0 := by
  have c0 : compIdx i0 = i13 := by decide
  have c1 : compIdx i1 = i12 := by decide
  have c2 : compIdx i2 = i11 := by decide
  have c3 : compIdx i3 = i10 := by decide
  have c4 : compIdx i4 = i9  := by decide
  have c5 : compIdx i5 = i8  := by decide
  have c6 : compIdx i6 = i7  := by decide
  have h0 : (f i0 + f i13) % 2 = 0 := by have := hp i0; rw [c0] at this; omega
  have h1 : (f i1 + f i12) % 2 = 0 := by have := hp i1; rw [c1] at this; omega
  have h2 : (f i2 + f i11) % 2 = 0 := by have := hp i2; rw [c2] at this; omega
  have h3 : (f i3 + f i10) % 2 = 0 := by have := hp i3; rw [c3] at this; omega
  have h4 : (f i4 + f i9) % 2 = 0 := by have := hp i4; rw [c4] at this; omega
  have h5 : (f i5 + f i8) % 2 = 0 := by have := hp i5; rw [c5] at this; omega
  have h6 : (f i6 + f i7) % 2 = 0 := by have := hp i6; rw [c6] at this; omega
  simp only [sum14]; omega

private theorem mul_mod2_diff (a da b db : Int) :
    ((a + 2 * da) * (b + 2 * db) - a * b) % 2 = 0 := by
  have h : (a + 2 * da) * (b + 2 * db) - a * b =
      2 * (a * db + da * b + 2 * da * db) := by
    simp only [Int.add_mul, Int.mul_add]
    have h1 : a * (2 * db) = 2 * (a * db) := by
      rw [← Int.mul_assoc, Int.mul_comm a 2, Int.mul_assoc]
    have h2 : (2 * da) * b = 2 * (da * b) := Int.mul_assoc 2 da b
    have h3 : (2 * da) * (2 * db) = 2 * (2 * da * db) := by
      rw [Int.mul_assoc 2 da (2 * db), ← Int.mul_assoc da 2 db, Int.mul_comm da 2]
    rw [h1, h2, h3]
    omega
  omega

private theorem comm_center_mod2 {X Y : Mat14}
    (hX2 : ∀ u v, (X u v - X (compIdx u) (compIdx v)) % 2 = 0)
    (hY2 : ∀ u v, (Y u v - Y (compIdx u) (compIdx v)) % 2 = 0)
    (u v : Idx) :
    (matComm X Y u v - matComm X Y (compIdx u) (compIdx v)) % 2 = 0 := by
  simp only [matComm, matSub, matMul, ← sum14_sub]
  apply sum14_pair_mod2
  intro k
  
  obtain ⟨ax, hax⟩ : ∃ a, X u k - X (compIdx u) (compIdx k) = 2 * a := Int.dvd_iff_emod_eq_zero.mpr (hX2 u k)
  obtain ⟨by_, hby⟩ : ∃ b, Y k v - Y (compIdx k) (compIdx v) = 2 * b := Int.dvd_iff_emod_eq_zero.mpr (hY2 k v)
  obtain ⟨ay, hay⟩ : ∃ a, Y u k - Y (compIdx u) (compIdx k) = 2 * a := Int.dvd_iff_emod_eq_zero.mpr (hY2 u k)
  obtain ⟨bx, hbx⟩ : ∃ b, X k v - X (compIdx k) (compIdx v) = 2 * b := Int.dvd_iff_emod_eq_zero.mpr (hX2 k v)
  have hXeq : X u k = X (compIdx u) (compIdx k) + 2 * ax := by omega
  have hYeq : Y k v = Y (compIdx k) (compIdx v) + 2 * by_ := by omega
  have hYeq2 : Y u k = Y (compIdx u) (compIdx k) + 2 * ay := by omega
  have hXeq2 : X k v = X (compIdx k) (compIdx v) + 2 * bx := by omega
  have d1 := mul_mod2_diff (X (compIdx u) (compIdx k)) ax (Y (compIdx k) (compIdx v)) by_
  have d2 := mul_mod2_diff (Y (compIdx u) (compIdx k)) ay (X (compIdx k) (compIdx v)) bx
  rw [← hXeq, ← hYeq] at d1
  rw [← hYeq2, ← hXeq2] at d2
  obtain ⟨axc, haxc⟩ : ∃ a, X u (compIdx k) - X (compIdx u) k = 2 * a := by
    have := hX2 u (compIdx k); rw [compIdx_compIdx] at this; exact Int.dvd_iff_emod_eq_zero.mpr this
  obtain ⟨byc, hbyc⟩ : ∃ b, Y (compIdx k) v - Y k (compIdx v) = 2 * b := by
    have := hY2 (compIdx k) v; rw [compIdx_compIdx] at this; exact Int.dvd_iff_emod_eq_zero.mpr this
  obtain ⟨ayc, hayc⟩ : ∃ a, Y u (compIdx k) - Y (compIdx u) k = 2 * a := by
    have := hY2 u (compIdx k); rw [compIdx_compIdx] at this; exact Int.dvd_iff_emod_eq_zero.mpr this
  obtain ⟨bxc, hbxc⟩ : ∃ b, X (compIdx k) v - X k (compIdx v) = 2 * b := by
    have := hX2 (compIdx k) v; rw [compIdx_compIdx] at this; exact Int.dvd_iff_emod_eq_zero.mpr this
  have hXceq : X u (compIdx k) = X (compIdx u) k + 2 * axc := by omega
  have hYceq : Y (compIdx k) v = Y k (compIdx v) + 2 * byc := by omega
  have hYceq2 : Y u (compIdx k) = Y (compIdx u) k + 2 * ayc := by omega
  have hXceq2 : X (compIdx k) v = X k (compIdx v) + 2 * bxc := by omega
  have dc1 := mul_mod2_diff (X (compIdx u) k) axc (Y k (compIdx v)) byc
  have dc2 := mul_mod2_diff (Y (compIdx u) k) ayc (X k (compIdx v)) bxc
  rw [← hXceq, ← hYceq] at dc1
  rw [← hYceq2, ← hXceq2] at dc2
  obtain ⟨q1, hq1⟩ : ∃ q, X u k * Y k v - X (compIdx u) (compIdx k) * Y (compIdx k) (compIdx v) = 2 * q :=
    Int.dvd_iff_emod_eq_zero.mpr d1
  obtain ⟨q2, hq2⟩ : ∃ q, Y u k * X k v - Y (compIdx u) (compIdx k) * X (compIdx k) (compIdx v) = 2 * q :=
    Int.dvd_iff_emod_eq_zero.mpr d2
  obtain ⟨qc1, hqc1⟩ : ∃ q, X u (compIdx k) * Y (compIdx k) v - X (compIdx u) k * Y k (compIdx v) = 2 * q :=
    Int.dvd_iff_emod_eq_zero.mpr dc1
  obtain ⟨qc2, hqc2⟩ : ∃ q, Y u (compIdx k) * X (compIdx k) v - Y (compIdx u) k * X k (compIdx v) = 2 * q :=
    Int.dvd_iff_emod_eq_zero.mpr dc2
  have htot :
      ((X u k * Y k v - Y u k * X k v) - (X (compIdx u) k * Y k (compIdx v) - Y (compIdx u) k * X k (compIdx v))) +
      ((X u (compIdx k) * Y (compIdx k) v - Y u (compIdx k) * X (compIdx k) v) -
       (X (compIdx u) (compIdx k) * Y (compIdx k) (compIdx v) - Y (compIdx u) (compIdx k) * X (compIdx k) (compIdx v))) =
      2 * (q1 - q2 + qc1 - qc2) := by
    omega
  omega

private theorem comm_anti_mod2 {X Y : Mat14}
    (hX1 : ∀ i j, X i j = - X j i)
    (hY1 : ∀ i j, Y i j = - Y j i)
    (hX2 : ∀ u v, (X u v - X (compIdx u) (compIdx v)) % 2 = 0)
    (hY2 : ∀ u v, (Y u v - Y (compIdx u) (compIdx v)) % 2 = 0)
    (u : Idx) :
    matComm X Y u (compIdx u) % 2 = 0 := by
  simp only [matComm, matSub, matMul, ← sum14_sub]
  apply sum14_pair_mod2
  intro k
  have hx1 : (X u k - X (compIdx u) (compIdx k)) % 2 = 0 := hX2 u k
  have hy1 : (Y k (compIdx u) - Y (compIdx k) u) % 2 = 0 := by
    have := hY2 k (compIdx u); rwa [compIdx_compIdx] at this
  have hy2 : (Y u k - Y (compIdx u) (compIdx k)) % 2 = 0 := hY2 u k
  have hx2 : (X k (compIdx u) - X (compIdx k) u) % 2 = 0 := by
    have := hX2 k (compIdx u); rwa [compIdx_compIdx] at this
  obtain ⟨ax, hax⟩ : ∃ a, X u k - X (compIdx u) (compIdx k) = 2 * a := Int.dvd_iff_emod_eq_zero.mpr hx1
  obtain ⟨by_, hby⟩ : ∃ b, Y k (compIdx u) - Y (compIdx k) u = 2 * b := Int.dvd_iff_emod_eq_zero.mpr hy1
  obtain ⟨ay, hay⟩ : ∃ a, Y u k - Y (compIdx u) (compIdx k) = 2 * a := Int.dvd_iff_emod_eq_zero.mpr hy2
  obtain ⟨bx, hbx⟩ : ∃ b, X k (compIdx u) - X (compIdx k) u = 2 * b := Int.dvd_iff_emod_eq_zero.mpr hx2
  have hXckcu : X (compIdx k) (compIdx u) = - (X u k - 2 * ax) := by
    rw [hX1 (compIdx k) (compIdx u)]; omega
  have hYckcu : Y (compIdx k) (compIdx u) = - (Y u k - 2 * ay) := by
    rw [hY1 (compIdx k) (compIdx u)]; omega
  have hXuck : X u (compIdx k) = - (X k (compIdx u) - 2 * bx) := by
    rw [hX1 u (compIdx k)]; omega
  have hYuck : Y u (compIdx k) = - (Y k (compIdx u) - 2 * by_) := by
    rw [hY1 u (compIdx k)]; omega
  rw [hXckcu, hYckcu, hXuck, hYuck]
  have h2r : ∀ x y : Int, x * (2 * y) = 2 * (x * y) := fun x y => by
    rw [← Int.mul_assoc, Int.mul_comm x 2, Int.mul_assoc]
  have h2l : ∀ x y : Int, (2 * x) * y = 2 * (x * y) := fun x y =>
    Int.mul_assoc 2 x y
  have m1 : X u k * Y k (compIdx u) = Y k (compIdx u) * X u k := Int.mul_comm _ _
  have m2 : Y u k * X k (compIdx u) = X k (compIdx u) * Y u k := Int.mul_comm _ _
  simp only [Int.sub_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg, h2r, h2l, m1, m2]
  omega
private theorem mul_mod4_even_diff (a da b db : Int) :
    ((a + 2 * da) * (b + 2 * db) - a * b) % 4 = (2 * (a * db + da * b)) % 4 := by
  have h : (a + 2 * da) * (b + 2 * db) - a * b =
      2 * (a * db + da * b) + 4 * (da * db) := by
    simp only [Int.add_mul, Int.mul_add]
    have h1 : a * (2 * db) = 2 * (a * db) := by
      rw [← Int.mul_assoc, Int.mul_comm a 2, Int.mul_assoc]
    have h2 : (2 * da) * b = 2 * (da * b) := Int.mul_assoc 2 da b
    have h3 : (2 * da) * (2 * db) = 4 * (da * db) := by
      rw [Int.mul_assoc 2 da (2 * db), ← Int.mul_assoc da 2 db, Int.mul_comm da 2,
          Int.mul_assoc 2 da db, ← Int.mul_assoc 2 2 (da * db)]
      rfl
    rw [h1, h2, h3]
    omega
  rw [h]
  omega

private theorem pair_swap_mod4 (a da b db c dc d dd : Int) :
    (((a + 2 * da) * (b + 2 * db) - (c + 2 * dc) * (d + 2 * dd)) +
     ((c + 2 * dc) * (d + 2 * dd) - (a + 2 * da) * (b + 2 * db))) % 4 = 0 := by
  omega

private theorem sum14_pair_mod4 (f : Idx → Int)
    (hp : ∀ k : Idx, (f k + f (compIdx k)) % 4 = 0) :
    sum14 f % 4 = 0 := by
  have c0 : compIdx i0 = i13 := by decide
  have c1 : compIdx i1 = i12 := by decide
  have c2 : compIdx i2 = i11 := by decide
  have c3 : compIdx i3 = i10 := by decide
  have c4 : compIdx i4 = i9 := by decide
  have c5 : compIdx i5 = i8 := by decide
  have c6 : compIdx i6 = i7 := by decide
  have h0 := hp i0; rw [c0] at h0
  have h1 := hp i1; rw [c1] at h1
  have h2 := hp i2; rw [c2] at h2
  have h3 := hp i3; rw [c3] at h3
  have h4 := hp i4; rw [c4] at h4
  have h5 := hp i5; rw [c5] at h5
  have h6 := hp i6; rw [c6] at h6
  simp only [sum14]
  omega
private theorem two_mul_left (a b : Int) : (2 * a) * b = 2 * (a * b) :=
  Int.mul_assoc 2 a b

private theorem two_mul_right (a b : Int) : a * (2 * b) = 2 * (a * b) := by
  rw [← Int.mul_assoc, Int.mul_comm a 2, Int.mul_assoc]

private theorem cross_pair_mod4
    (A1 A2 B1 B2 da1 da2 db1 db2 : Int)
    (hpa : (da1 + da2) % 2 = 0)
    (hpb : (db1 + db2) % 2 = 0)
    (hdA : (A1 - A2) % 2 = 0)
    (hdB : (B1 - B2) % 2 = 0) :
    (2 * (A1 * db1 + da1 * B1) + 2 * (A2 * db2 + da2 * B2)) % 4 = 0 := by
  obtain ⟨qa, hqa⟩ := Int.dvd_iff_emod_eq_zero.mpr hpa
  obtain ⟨qb, hqb⟩ := Int.dvd_iff_emod_eq_zero.mpr hpb
  obtain ⟨dA, hdA'⟩ := Int.dvd_iff_emod_eq_zero.mpr hdA
  obtain ⟨dB, hdB'⟩ := Int.dvd_iff_emod_eq_zero.mpr hdB
  have ha2 : da2 = 2 * qa - da1 := by omega
  have hb2 : db2 = 2 * qb - db1 := by omega
  have hA2 : A2 = A1 - 2 * dA := by omega
  have hB2 : B2 = B1 - 2 * dB := by omega
  rw [ha2, hb2, hA2, hB2]
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, two_mul_left, two_mul_right]
  omega

private theorem comm_tau_mod4 {X Y : Mat14}
    (hX1 : ∀ u v, X u v = - X v u)
    (hY1 : ∀ u v, Y u v = - Y v u)
    (hX2 : ∀ u v, (X u v - X (compIdx u) (compIdx v)) % 2 = 0)
    (hY2 : ∀ u v, (Y u v - Y (compIdx u) (compIdx v)) % 2 = 0)
    (u v : Idx) :
    (matComm X Y u v - matComm X Y (compIdx u) (compIdx v)) % 4 = 0 := by
  simp only [matComm, matSub, matMul, ← sum14_sub]
  apply sum14_pair_mod4
  intro k
  obtain ⟨ax, hax⟩ : ∃ a, X u k - X (compIdx u) (compIdx k) = 2 * a :=
    Int.dvd_iff_emod_eq_zero.mpr (hX2 u k)
  obtain ⟨by_, hby⟩ : ∃ b, Y k v - Y (compIdx k) (compIdx v) = 2 * b :=
    Int.dvd_iff_emod_eq_zero.mpr (hY2 k v)
  obtain ⟨ay, hay⟩ : ∃ a, Y u k - Y (compIdx u) (compIdx k) = 2 * a :=
    Int.dvd_iff_emod_eq_zero.mpr (hY2 u k)
  obtain ⟨bx, hbx⟩ : ∃ b, X k v - X (compIdx k) (compIdx v) = 2 * b :=
    Int.dvd_iff_emod_eq_zero.mpr (hX2 k v)
  have hXuk : X u k = X (compIdx u) (compIdx k) + 2 * ax := by omega
  have hYkv : Y k v = Y (compIdx k) (compIdx v) + 2 * by_ := by omega
  have hYuk : Y u k = Y (compIdx u) (compIdx k) + 2 * ay := by omega
  have hXkv : X k v = X (compIdx k) (compIdx v) + 2 * bx := by omega
  have hX2_uck : (X u (compIdx k) - X (compIdx u) k) % 2 = 0 := by
    have h := hX2 u (compIdx k); simp only [compIdx_compIdx] at h; exact h
  have hY2_ckv : (Y (compIdx k) v - Y k (compIdx v)) % 2 = 0 := by
    have h := hY2 (compIdx k) v; simp only [compIdx_compIdx] at h; exact h
  have hY2_uck : (Y u (compIdx k) - Y (compIdx u) k) % 2 = 0 := by
    have h := hY2 u (compIdx k); simp only [compIdx_compIdx] at h; exact h
  have hX2_ckv : (X (compIdx k) v - X k (compIdx v)) % 2 = 0 := by
    have h := hX2 (compIdx k) v; simp only [compIdx_compIdx] at h; exact h
  obtain ⟨ax', hax'⟩ : ∃ a, X u (compIdx k) - X (compIdx u) k = 2 * a :=
    Int.dvd_iff_emod_eq_zero.mpr hX2_uck
  obtain ⟨by', hby'⟩ : ∃ b, Y (compIdx k) v - Y k (compIdx v) = 2 * b :=
    Int.dvd_iff_emod_eq_zero.mpr hY2_ckv
  obtain ⟨ay', hay'⟩ : ∃ a, Y u (compIdx k) - Y (compIdx u) k = 2 * a :=
    Int.dvd_iff_emod_eq_zero.mpr hY2_uck
  obtain ⟨bx', hbx'⟩ : ∃ b, X (compIdx k) v - X k (compIdx v) = 2 * b :=
    Int.dvd_iff_emod_eq_zero.mpr hX2_ckv
  have hXuck : X u (compIdx k) = X (compIdx u) k + 2 * ax' := by omega
  have hYckv : Y (compIdx k) v = Y k (compIdx v) + 2 * by' := by omega
  have hYuck : Y u (compIdx k) = Y (compIdx u) k + 2 * ay' := by omega
  have hXckv : X (compIdx k) v = X k (compIdx v) + 2 * bx' := by omega
  have m1 := mul_mod4_even_diff (X (compIdx u) (compIdx k)) ax (Y (compIdx k) (compIdx v)) by_
  have m2 := mul_mod4_even_diff (Y (compIdx u) (compIdx k)) ay (X (compIdx k) (compIdx v)) bx
  have m3 := mul_mod4_even_diff (X (compIdx u) k) ax' (Y k (compIdx v)) by'
  have m4 := mul_mod4_even_diff (Y (compIdx u) k) ay' (X k (compIdx v)) bx'
  rw [← hXuk, ← hYkv] at m1
  rw [← hYuk, ← hXkv] at m2
  rw [← hXuck, ← hYckv] at m3
  rw [← hYuck, ← hXckv] at m4
  have h_par_X : (ax + ax') % 2 = 0 := by
    have h1 := hX2 k u
    have h2 := hX2 (compIdx k) u
    have e1 : X k u = - X u k := hX1 _ _
    have e2 : X (compIdx k) (compIdx u) = - X (compIdx u) (compIdx k) := hX1 _ _
    have e3 : X (compIdx k) u = - X u (compIdx k) := hX1 _ _
    have e4 : X (compIdx (compIdx k)) (compIdx u) = - X (compIdx u) k := by
      rw [compIdx_compIdx]; exact hX1 _ _
    omega
  have h_par_Y : (by_ + by') % 2 = 0 := by
    have h1 := hY2 k v
    have h2 := hY2 (compIdx k) v
    have e1 : Y v k = - Y k v := hY1 _ _
    have e2 : Y (compIdx v) (compIdx k) = - Y (compIdx k) (compIdx v) := hY1 _ _
    have e3 : Y v (compIdx k) = - Y (compIdx k) v := hY1 _ _
    have e4 : Y (compIdx v) (compIdx (compIdx k)) = - Y k (compIdx v) := by
      rw [compIdx_compIdx]; exact hY1 _ _
    omega
  have h_par_Y2 : (ay + ay') % 2 = 0 := by
    have h1 := hY2 k u
    have h2 := hY2 (compIdx k) u
    have e1 : Y k u = - Y u k := hY1 _ _
    have e2 : Y (compIdx k) (compIdx u) = - Y (compIdx u) (compIdx k) := hY1 _ _
    have e3 : Y (compIdx k) u = - Y u (compIdx k) := hY1 _ _
    have e4 : Y (compIdx (compIdx k)) (compIdx u) = - Y (compIdx u) k := by
      rw [compIdx_compIdx]; exact hY1 _ _
    omega
  have h_par_X2 : (bx + bx') % 2 = 0 := by
    have h1 := hX2 k v
    have h2 := hX2 (compIdx k) v
    have e1 : X v k = - X k v := hX1 _ _
    have e2 : X (compIdx v) (compIdx k) = - X (compIdx k) (compIdx v) := hX1 _ _
    have e3 : X v (compIdx k) = - X (compIdx k) v := hX1 _ _
    have e4 : X (compIdx v) (compIdx (compIdx k)) = - X k (compIdx v) := by
      rw [compIdx_compIdx]; exact hX1 _ _
    omega
  have h_diff_X : (X (compIdx u) (compIdx k) - X (compIdx u) k) % 2 = 0 := by
    have e1 : X (compIdx u) (compIdx k) = - X (compIdx k) (compIdx u) := hX1 _ _
    have e2 : X u (compIdx k) = - X (compIdx k) u := hX1 _ _
    have e3 : X (compIdx u) k = - X k (compIdx u) := hX1 _ _
    have e4 : X u k = - X k u := hX1 _ _
    have h1 := hX2 k u
    have h2 := hX2 (compIdx k) u
    simp only [compIdx_compIdx] at h2
    omega
  have h_diff_Y : (Y (compIdx k) (compIdx v) - Y k (compIdx v)) % 2 = 0 := by
    have e1 : Y (compIdx k) (compIdx v) = - Y (compIdx v) (compIdx k) := hY1 _ _
    have e2 : Y k (compIdx v) = - Y (compIdx v) k := hY1 _ _
    have e3 : Y (compIdx k) v = - Y v (compIdx k) := hY1 _ _
    have e4 : Y k v = - Y v k := hY1 _ _
    have h1 := hY2 k v
    have h2 := hY2 (compIdx k) v
    simp only [compIdx_compIdx] at h2
    omega
  have sum1_mod4 := cross_pair_mod4
    (X (compIdx u) (compIdx k)) (X (compIdx u) k)
    (Y (compIdx k) (compIdx v)) (Y k (compIdx v))
    ax ax' by_ by' h_par_X h_par_Y h_diff_X h_diff_Y
  have sum2_mod4 := cross_pair_mod4
    (Y (compIdx u) (compIdx k)) (Y (compIdx u) k)
    (X (compIdx k) (compIdx v)) (X k (compIdx v))
    ay ay' bx bx' h_par_Y2 h_par_X2 h_diff_Y h_diff_X
  omega


end Cl40GenCheck
