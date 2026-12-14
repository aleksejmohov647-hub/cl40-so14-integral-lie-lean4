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

/-! ### Part 4b-3B: Commutator invariance of inv9 and main theorem two_F013_not_in_L5 -/

private theorem comm_tau_mod4 {X Y : Mat14}
    (hX : inv9 X = true) (hY : inv9 Y = true) :
    tau (commMat X Y) % 4 = 0 := by
  have hX1 : ∀ u v : Idx, X u v = -X v u := fun u v =>
    of_decide_eq_true ((List.all_eq_true.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp hX).1).1 u (List.mem_finRange u))
      |> fun h => List.all_eq_true.mp h v (List.mem_finRange v))
  have hY1 : ∀ u v : Idx, Y u v = -Y v u := fun u v =>
    of_decide_eq_true ((List.all_eq_true.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp hY).1).1 u (List.mem_finRange u))
      |> fun h => List.all_eq_true.mp h v (List.mem_finRange v))
  have hX2 : ∀ u v : Idx, (X u v - X (compIdx u) (compIdx v)) % 2 = 0 := fun u v =>
    of_decide_eq_true ((List.all_eq_true.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp hX).1).2 u (List.mem_finRange u))
      |> fun h => List.all_eq_true.mp h v (List.mem_finRange v))
  have hY2 : ∀ u v : Idx, (Y u v - Y (compIdx u) (compIdx v)) % 2 = 0 := fun u v =>
    of_decide_eq_true ((List.all_eq_true.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp hY).1).2 u (List.mem_finRange u))
      |> fun h => List.all_eq_true.mp h v (List.mem_finRange v))
  let term (u k : Idx) : Int :=
    X u k * Y k (compIdx u) - Y u k * X k (compIdx u)
  have htau : tau (commMat X Y) = ∑ u : Idx, ∑ k : Idx, term u k := by
    unfold tau commMat term
    apply Finset.sum_congr rfl
    intro u _
    rw [← Finset.sum_sub_distrib]
  rw [htau]
  have hsplit14 : ∀ g : Idx → Int,
      (∑ x : Idx, g x) =
      ∑ i : Fin 7,
        (g ⟨i.1, Nat.lt_trans i.2 (by decide)⟩ +
         g (compIdx ⟨i.1, Nat.lt_trans i.2 (by decide)⟩)) := by
    intro g
    rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    ext
    simp [compIdx]
    omega
  rw [hsplit14]
  have hmod7 : ∀ s : Fin 7 → Int,
      (∀ i : Fin 7, s i % 4 = 0) → (∑ i : Fin 7, s i) % 4 = 0 := by
    intro s hs
    induction s using Fin.consInduction with
    | zero => simp
    | cons x xs ih =>
      rw [Fin.sum_univ_succ]
      have hx0 : x % 4 = 0 := hs 0
      have hxs0 : (∑ i : Fin _, xs i) % 4 = 0 := ih (fun i => hs i.succ)
      omega
  apply hmod7
  intro i
  let u : Idx := ⟨i.1, Nat.lt_trans i.2 (by decide)⟩
  change ((∑ k : Idx, term u k) + (∑ k : Idx, term (compIdx u) k)) % 4 = 0
  rw [hsplit14 (term u), hsplit14 (term (compIdx u)), ← Finset.sum_add_distrib]
  apply hmod7
  intro j
  let k : Idx := ⟨j.1, Nat.lt_trans j.2 (by decide)⟩
  change (((term u k + term u (compIdx k)) +
           (term (compIdx u) k + term (compIdx u) (compIdx k)))) % 4 = 0
  by_cases hij : i = j
  · subst hij
    -- u = k
    have h1 : (term u u + term u (compIdx u)) % 4 = 0 :=
      comm_diag_pair_mod4 hX1 hY1 u
    have h2 : (term (compIdx u) u + term (compIdx u) (compIdx u)) % 4 = 0 := by
      have hcomm :
          term (compIdx u) u + term (compIdx u) (compIdx u) =
          term u u + term u (compIdx u) := by
        dsimp [term]
        rw [compIdx_compIdx u]
        have hx0 : X u u = 0 := by have := hX1 u u; omega
        have hy0 : Y u u = 0 := by have := hY1 u u; omega
        have hxc0 : X (compIdx u) (compIdx u) = 0 := by
          have := hX1 (compIdx u) (compIdx u); omega
        have hyc0 : Y (compIdx u) (compIdx u) = 0 := by
          have := hY1 (compIdx u) (compIdx u); omega
        have hXcu : X (compIdx u) u = -X u (compIdx u) := hX1 (compIdx u) u
        have hYcu : Y (compIdx u) u = -Y u (compIdx u) := hY1 (compIdx u) u
        rw [hx0, hy0, hxc0, hyc0, hXcu, hYcu]
        simp only [Int.zero_mul, Int.mul_zero, Int.sub_zero, Int.zero_sub,
                   Int.neg_mul, Int.mul_neg, Int.neg_neg]
        omega
      rw [hcomm]
      exact h1
    omega
  · -- i ≠ j, so u, compIdx u, k, compIdx k are four distinct indices: apply comm_quad_mod4
    exact comm_quad_mod4 hX1 hY1 hX2 hY2 u k

private theorem inv9_comm {X Y : Mat14}
    (hX : inv9 X = true) (hY : inv9 Y = true) :
    inv9 (commMat X Y) = true := by
  have hskew : ∀ u v : Idx, commMat X Y u v = -commMat X Y v u := by
    intro u v
    exact commMat_skew
      (fun a b => of_decide_eq_true ((List.all_eq_true.mp (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp hX).1).1 a (List.mem_finRange a))
        |> fun h => List.all_eq_true.mp h b (List.mem_finRange b)))
      (fun a b => of_decide_eq_true ((List.all_eq_true.mp (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp hY).1).1 a (List.mem_finRange a))
        |> fun h => List.all_eq_true.mp h b (List.mem_finRange b)))
      u v
  have hcent : ∀ u v : Idx, (commMat X Y u v - commMat X Y (compIdx u) (compIdx v)) % 2 = 0 := by
    intro u v
    exact commMat_center
      (fun a b => of_decide_eq_true ((List.all_eq_true.mp (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp hX).1).1 a (List.mem_finRange a))
        |> fun h => List.all_eq_true.mp h b (List.mem_finRange b)))
      (fun a b => of_decide_eq_true ((List.all_eq_true.mp (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp hY).1).1 a (List.mem_finRange a))
        |> fun h => List.all_eq_true.mp h b (List.mem_finRange b)))
      (fun a b => of_decide_eq_true ((List.all_eq_true.mp (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp hX).1).2 a (List.mem_finRange a))
        |> fun h => List.all_eq_true.mp h b (List.mem_finRange b)))
      (fun a b => of_decide_eq_true ((List.all_eq_true.mp (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp hY).1).2 a (List.mem_finRange a))
        |> fun h => List.all_eq_true.mp h b (List.mem_finRange b)))
      u v
  have htau4 : tau (commMat X Y) % 4 = 0 := comm_tau_mod4 hX hY
  unfold inv9
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [List.all_eq_true]
    intro u _
    rw [List.all_eq_true]
    intro v _
    exact decide_eq_true (hskew u v)
  · rw [List.all_eq_true]
    intro u _
    rw [List.all_eq_true]
    intro v _
    exact decide_eq_true (hcent u v)
  · exact decide_eq_true htau4

private theorem inv9_of_inL5 {M : Mat14} (h : InL5 M) : inv9 M = true := by
  induction h with
  | of_gen i =>
    fin_cases i <;> decide
  | add _ _ ih1 ih2 =>
    exact inv9_add ih1 ih2
  | sub _ _ ih1 ih2 =>
    exact inv9_sub ih1 ih2
  | neg _ ih =>
    exact inv9_neg ih
  | comm _ _ ih1 ih2 =>
    exact inv9_comm ih1 ih2

theorem two_F013_not_in_L5 : ¬ InL5 twoF013Mat := by
  intro h
  have h1 : inv9 twoF013Mat = true := inv9_of_inL5 h
  have h2 : inv9 twoF013Mat = false := twoF013_inv9_false
  rw [h1] at h2
  cases h2

end Cl40GenCheck

