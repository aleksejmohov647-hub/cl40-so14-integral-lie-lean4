namespace EvenClifford01a

def sumNat : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumNat k f + f k

theorem sumNat_congr : ∀ (k : Nat) (f g : Nat → Int),
    (∀ m, m < k → f m = g m) → sumNat k f = sumNat k g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
    unfold sumNat
    rw [sumNat_congr k f g (fun m hm => h m (Nat.lt_succ_of_lt hm)), h k (Nat.lt_succ_self k)]

theorem sumNat_add : ∀ (k : Nat) (f g : Nat → Int),
    sumNat k (fun m => f m + g m) = sumNat k f + sumNat k g
  | 0, _, _ => rfl
  | k + 1, f, g => by unfold sumNat; rw [sumNat_add k f g]; dsimp only; omega

theorem sumNat_smul : ∀ (k : Nat) (c : Int) (f : Nat → Int),
    sumNat k (fun m => c * f m) = c * sumNat k f
  | 0, _, _ => by simp [sumNat]
  | k + 1, c, f => by unfold sumNat; rw [sumNat_smul k c f]; dsimp only; rw [Int.mul_add]

theorem sumNat_single (k target : Nat) (f : Nat → Int)
    (ht : target < k) (hzero : ∀ m, m < k → m ≠ target → f m = 0) :
    sumNat k f = f target := by
  induction k with
  | zero => exact absurd ht (Nat.not_lt_zero target)
  | succ n ih =>
    unfold sumNat
    by_cases hnt : n = target
    · subst hnt
      have hsum0 : ∀ r, (∀ m, m < r → f m = 0) → sumNat r f = 0 := by
        intro r; induction r with
        | zero => intro _; rfl
        | succ m' ihm =>
          intro hr; unfold sumNat
          rw [ihm (fun x hx => hr x (Nat.lt_succ_of_lt hx)), hr m' (Nat.lt_succ_self m')]; rfl
      rw [hsum0 n (fun m hm => hzero m (Nat.lt_succ_of_lt hm) (Nat.ne_of_lt hm)), Int.zero_add]
    · have ht' : target < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ht) (Ne.symm hnt)
      rw [ih ht' (fun m hm hne => hzero m (Nat.lt_succ_of_lt hm) hne), hzero n (Nat.lt_succ_self n) hnt, Int.add_zero]

abbrev Mat (N : Nat) := Fin N → Fin N → Int
def matAdd {N : Nat} (A B : Mat N) : Mat N := fun i j => A i j + B i j
def matSub {N : Nat} (A B : Mat N) : Mat N := fun i j => A i j - B i j
def matSmul {N : Nat} (c : Int) (A : Mat N) : Mat N := fun i j => c * A i j
def matMul {N : Nat} (A B : Mat N) : Mat N := fun i j =>
  sumNat N (fun k => if hk : k < N then A i ⟨k, hk⟩ * B ⟨k, hk⟩ j else 0)
def bracket {N : Nat} (A B : Mat N) : Mat N := matSub (matMul A B) (matMul B A)

end EvenClifford01a
