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
/-! ### Part 4b-3: Closure of Invariant9 under Lie bracket & main obstruction theorem -/

private theorem add_emod4_zero {a b : Int} (ha : a % 4 = 0) (hb : b % 4 = 0) :
    (a + b) % 4 = 0 := by
  omega

theorem inv9_comm {X Y : Mat14} (hX : Invariant9 X) (hY : Invariant9 Y) :
    Invariant9 (matComm X Y) := by
  rcases hX with ⟨hX1, hX2, hX3, _⟩
  rcases hY with ⟨hY1, hY2, hY3, _⟩
  refine ⟨matComm_skew X Y hX1 hY1, ?_, ?_, ?_⟩
  · intro u v
    have h1 := matMul_compIdx_symm X Y hX2 hY2 u v
    have h2 := matMul_compIdx_symm Y X hY2 hX2 u v
    simp only [matComm, matSub]
    omega
  · intro u
    simp only [matComm, matSub, matMul, sum14]
    have hterm : ∀ k : Idx,
        (X u k * Y k (compIdx u) - Y u k * X k (compIdx u)) % 2 = 0 := by
      intro k
      have hx_diff : (X u k - X (compIdx u) (compIdx k)) % 2 = 0 := hX2 u k
      have hy_diff : (Y k (compIdx u) - Y (compIdx k) u) % 2 = 0 := by
        have := hY2 k (compIdx u)
        rwa [compIdx_compIdx u] at this
      have hx_pair : (X k (compIdx u) - X (compIdx k) u) % 2 = 0 := by
        have := hX2 k (compIdx u)
        rwa [compIdx_compIdx u] at this
      have hy_pair : (Y u k - Y (compIdx u) (compIdx k)) % 2 = 0 := hY2 u k
      have hx_s1 : X (compIdx u) (compIdx k) = -X (compIdx k) (compIdx u) :=
        hX1 (compIdx u) (compIdx k)
      have hx_s2 : X (compIdx k) u = -X u (compIdx k) := hX1 (compIdx k) u
      have hy_s1 : Y (compIdx k) u = -Y u (compIdx k) := hY1 (compIdx k) u
      have hy_s2 : Y (compIdx u) (compIdx k) = -Y (compIdx k) (compIdx u) :=
        hY1 (compIdx u) (compIdx k)
      have hsplit : X u k * Y k (compIdx u) - Y u k * X k (compIdx u) =
          (X u k - X (compIdx u) (compIdx k)) * Y k (compIdx u) +
          X (compIdx u) (compIdx k) * (Y k (compIdx u) - Y (compIdx k) u) -
          (Y u k - Y (compIdx u) (compIdx k)) * X k (compIdx u) -
          Y (compIdx u) (compIdx k) * (X k (compIdx u) - X (compIdx k) u) := by
        rw [Int.sub_mul, Int.mul_sub, Int.sub_mul, Int.mul_sub]
        rw [hx_s1, hx_s2, hy_s1, hy_s2]
        simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
        rw [Int.mul_comm (X (compIdx k) (compIdx u)) (Y u (compIdx k)),
            Int.mul_comm (Y (compIdx k) (compIdx u)) (X u (compIdx k))]
        omega
      rw [hsplit]
      have h1 : ((X u k - X (compIdx u) (compIdx k)) * Y k (compIdx u)) % 2 = 0 := by
        rw [Int.mul_comm]; exact mul_emod_eq_zero _ _ 2 hx_diff
      have h2 : (X (compIdx u) (compIdx k) * (Y k (compIdx u) - Y (compIdx k) u)) % 2 = 0 :=
        mul_emod_eq_zero _ _ 2 hy_diff
      have h3 : ((Y u k - Y (compIdx u) (compIdx k)) * X k (compIdx u)) % 2 = 0 := by
        rw [Int.mul_comm]; exact mul_emod_eq_zero _ _ 2 hy_pair
      have h4 : (Y (compIdx u) (compIdx k) * (X k (compIdx u) - X (compIdx k) u)) % 2 = 0 :=
        mul_emod_eq_zero _ _ 2 hx_pair
      omega
    have h0 := hterm i0; have h1 := hterm i1; have h2 := hterm i2; have h3 := hterm i3
    have h4 := hterm i4; have h5 := hterm i5; have h6 := hterm i6; have h7 := hterm i7
    have h8 := hterm i8; have h9 := hterm i9; have h10 := hterm i10; have h11 := hterm i11
    have h12 := hterm i12; have h13 := hterm i13
    omega
  · simp only [tau, matComm, matSub, matMul, sum14]
    have hpair : ∀ u k : Idx,
        ((X u k * Y k (compIdx u) - Y u k * X k (compIdx u)) +
         (X (compIdx u) (compIdx k) * Y (compIdx k) u -
          Y (compIdx u) (compIdx k) * X (compIdx k) u)) % 4 = 0 := by
      intro u k
      have hx2 : (X u k - X (compIdx u) (compIdx k)) % 2 = 0 := hX2 u k
      have hy2 : (Y u k - Y (compIdx u) (compIdx k)) % 2 = 0 := hY2 u k
      have hxk2 : (X k (compIdx u) - X (compIdx k) u) % 2 = 0 := by
        have := hX2 k (compIdx u); rwa [compIdx_compIdx u] at this
      have hyk2 : (Y k (compIdx u) - Y (compIdx k) u) % 2 = 0 := by
        have := hY2 k (compIdx u); rwa [compIdx_compIdx u] at this
      have hx_s1 : X (compIdx k) u = -X u (compIdx k) := hX1 (compIdx k) u
      have hx_s2 : X (compIdx u) (compIdx k) = -X (compIdx k) (compIdx u) :=
        hX1 (compIdx u) (compIdx k)
      have hy_s1 : Y (compIdx k) u = -Y u (compIdx k) := hY1 (compIdx k) u
      have hy_s2 : Y (compIdx u) (compIdx k) = -Y (compIdx k) (compIdx u) :=
        hY1 (compIdx u) (compIdx k)
      set dx := (X u k - X (compIdx u) (compIdx k)) / 2
      set dy := (Y u k - Y (compIdx u) (compIdx k)) / 2
      set dxk := (X k (compIdx u) - X (compIdx k) u) / 2
      set dyk := (Y k (compIdx u) - Y (compIdx k) u) / 2
      have hdiv_x := Int.ediv_add_emod (X u k - X (compIdx u) (compIdx k)) 2
      have hdiv_y := Int.ediv_add_emod (Y u k - Y (compIdx u) (compIdx k)) 2
      have hdiv_xk := Int.ediv_add_emod (X k (compIdx u) - X (compIdx k) u) 2
      have hdiv_yk := Int.ediv_add_emod (Y k (compIdx u) - Y (compIdx k) u) 2
      have hX_rel : X u k = X (compIdx u) (compIdx k) + 2 * dx := by omega
      have hY_rel : Y u k = Y (compIdx u) (compIdx k) + 2 * dy := by omega
      have hXk_rel : X k (compIdx u) = X (compIdx k) u + 2 * dxk := by omega
      have hYk_rel : Y k (compIdx u) = Y (compIdx k) u + 2 * dyk := by omega
      have hid : (X u k * Y k (compIdx u) - Y u k * X k (compIdx u)) +
          (X (compIdx u) (compIdx k) * Y (compIdx k) u -
           Y (compIdx u) (compIdx k) * X (compIdx k) u) =
          4 * (dx * dyk - dy * dxk) := by
        rw [hX_rel, hY_rel, hXk_rel, hYk_rel, hx_s1, hx_s2, hy_s1, hy_s2]
        simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
                   Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_assoc]
        have hc1 : X (compIdx k) (compIdx u) * Y (compIdx k) u =
            Y (compIdx k) u * X (compIdx k) (compIdx u) := Int.mul_comm _ _
        have hc2 : X (compIdx k) (compIdx u) * dyk =
            dyk * X (compIdx k) (compIdx u) := Int.mul_comm _ _
        have hc3 : Y (compIdx k) (compIdx u) * dxk =
            dxk * Y (compIdx k) (compIdx u) := Int.mul_comm _ _
        rw [hc1, hc2, hc3]
        omega
      rw [hid]
      exact Int.mul_emod_right 4 _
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
    simp only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13]
    have hp00 := hpair i0 i0; have hp01 := hpair i0 i1; have hp02 := hpair i0 i2
    have hp03 := hpair i0 i3; have hp04 := hpair i0 i4; have hp05 := hpair i0 i5
    have hp06 := hpair i0 i6
    have hp10 := hpair i1 i0; have hp11 := hpair i1 i1; have hp12 := hpair i1 i2
    have hp13 := hpair i1 i3; have hp14 := hpair i1 i4; have hp15 := hpair i1 i5
    have hp16 := hpair i1 i6
    have hp20 := hpair i2 i0; have hp21 := hpair i2 i1; have hp22 := hpair i2 i2
    have hp23 := hpair i2 i3; have hp24 := hpair i2 i4; have hp25 := hpair i2 i5
    have hp26 := hpair i2 i6
    have hp30 := hpair i3 i0; have hp31 := hpair i3 i1; have hp32 := hpair i3 i2
    have hp33 := hpair i3 i3; have hp34 := hpair i3 i4; have hp35 := hpair i3 i5
    have hp36 := hpair i3 i6
    have hp40 := hpair i4 i0; have hp41 := hpair i4 i1; have hp42 := hpair i4 i2
    have hp43 := hpair i4 i3; have hp44 := hpair i4 i4; have hp45 := hpair i4 i5
    have hp46 := hpair i4 i6
    have hp50 := hpair i5 i0; have hp51 := hpair i5 i1; have hp52 := hpair i5 i2
    have hp53 := hpair i5 i3; have hp54 := hpair i5 i4; have hp55 := hpair i5 i5
    have hp56 := hpair i5 i6
    have hp60 := hpair i6 i0; have hp61 := hpair i6 i1; have hp62 := hpair i6 i2
    have hp63 := hpair i6 i3; have hp64 := hpair i6 i4; have hp65 := hpair i6 i5
    have hp66 := hpair i6 i6
    simp only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13] at hp00 hp01 hp02 hp03 hp04 hp05 hp06 hp10 hp11 hp12 hp13 hp14 hp15 hp16 hp20 hp21 hp22 hp23 hp24 hp25 hp26 hp30 hp31 hp32 hp33 hp34 hp35 hp36 hp40 hp41 hp42 hp43 hp44 hp45 hp46 hp50 hp51 hp52 hp53 hp54 hp55 hp56 hp60 hp61 hp62 hp63 hp64 hp65 hp66
    repeat (first | apply add_emod4_zero | assumption)

inductive InLieClosure : Mat14 → Prop where
  | genA0 : InLieClosure A0
  | genA1 : InLieClosure A1
  | genA2 : InLieClosure A2
  | genA3 : InLieClosure A3
  | genB0 : InLieClosure B0
  | genB1 : InLieClosure B1
  | genB2 : InLieClosure B2
  | genB3 : InLieClosure B3
  | add {X Y : Mat14} : InLieClosure X → InLieClosure Y → InLieClosure (matAdd X Y)
  | smul (c : Int) {X : Mat14} : InLieClosure X → InLieClosure (matSmul c X)
  | comm {X Y : Mat14} : InLieClosure X → InLieClosure Y → InLieClosure (matComm X Y)

theorem in_lie_closure_inv9 {X : Mat14} (h : InLieClosure X) : Invariant9 X := by
  rcases inv9_gens with ⟨hA0, hA1, hA2, hA3, hB0, hB1, hB2, hB3⟩
  induction h with
  | genA0 => exact hA0
  | genA1 => exact hA1
  | genA2 => exact hA2
  | genA3 => exact hA3
  | genB0 => exact hB0
  | genB1 => exact hB1
  | genB2 => exact hB2
  | genB3 => exact hB3
  | add _ _ ihX ihY => exact inv9_add ihX ihY
  | smul c _ ihX => exact inv9_smul c ihX
  | comm _ _ ihX ihY => exact inv9_comm ihX ihY

theorem two_F013_not_in_L5 : ¬ InLieClosure (matSmul 2 F013) := by
  intro h
  exact two_F013_not_inv9 (in_lie_closure_inv9 h)

end Cl40GenCheck
