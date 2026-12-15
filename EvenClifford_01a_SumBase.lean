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
def b2i (b : Bool) : Int := if b then 1 else 0
theorem bool_and_false (b : Bool) : (b && false) = false := by cases b <;> rfl
theorem nat_beq_self : ∀ n, Nat.beq n n = true

  | 0 => rfl | k + 1 => nat_beq_self k
theorem nat_eq_of_beq_true : ∀ {m n}, Nat.beq m n = true → m = n

  | 0, 0, _ => rfl | 0, _ + 1, h => by cases h | _ + 1, 0, h => by cases h
  | m + 1, n + 1, h => congrArg Nat.succ (nat_eq_of_beq_true h)
theorem fin_beq_true {N : Nat} {a b : Fin N} (h : a = b) : (a == b) = true := by subst h; exact nat_beq_self a.val
theorem fin_beq_false {N : Nat} {a b : Fin N} (h : a ≠ b) : (a == b) = false := by
  change Nat.beq a.val b.val = false; cases hb : Nat.beq a.val b.val
  · rfl
  · exact absurd (Fin.ext (nat_eq_of_beq_true hb)) h
theorem fin_bne_true {N : Nat} {a b : Fin N} (h : a ≠ b) : (a != b) = true := by change (!(a == b)) = true; rw [fin_beq_false h]; rfl

def F {N : Nat} (u v : Fin N) : Mat N := fun i j =>
  b2i ((u != v) && (u == i) && (v == j)) - b2i ((u != v) && (v == i) && (u == j))

theorem F_skew {N : Nat} (u v i j : Fin N) : F u v j i = - F u v i j := by
  unfold F
  by_cases huv : u = v
  · subst huv; omega
  · rw [fin_bne_true huv]
    by_cases hui : u = i <;> by_cases hvj : v = j <;> by_cases huj : u = j <;> by_cases hvi : v = i
    all_goals try (subst hui)
    all_goals try (subst hvj)
    all_goals try (subst huj)
    all_goals try (subst hvi)
    all_goals simp_all [fin_beq_true, fin_beq_false, bool_and_false, b2i]

theorem matMul_F_adj {N : Nat} (a b c i j : Fin N) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    matMul (F a b) (F b c) i j = b2i ((a == i) && (c == j)) := by
  unfold matMul
  have hsingle : sumNat N (fun m => if hm : m < N then F a b i ⟨m, hm⟩ * F b c ⟨m, hm⟩ j else 0) =
      (if hm : b.val < N then F a b i ⟨b.val, hm⟩ * F b c ⟨b.val, hm⟩ j else 0) := by
    apply sumNat_single N b.val _ b.isLt; intro m hm hmb; rw [dif_pos hm]
    have hmb_fin : b ≠ ⟨m, hm⟩ := fun h => hmb (congrArg Fin.val h).symm
    by_cases ham : a = ⟨m, hm⟩
    · have h2 : F b c ⟨m, hm⟩ j = 0 := by
        unfold F; rw [fin_bne_true hbc, fin_beq_false hmb_fin, fin_beq_false (fun h => hac (ham.trans h.symm))]; rfl
      rw [h2, Int.mul_zero]
    · have h1 : F a b i ⟨m, hm⟩ = 0 := by
        unfold F; rw [fin_bne_true hab, fin_beq_false ham, fin_beq_false hmb_fin, bool_and_false, bool_and_false]; rfl
      rw [h1, Int.zero_mul]
  rw [hsingle, dif_pos b.isLt]
  unfold F; rw [fin_bne_true hab, fin_bne_true hbc, fin_beq_true rfl, fin_beq_true rfl,
                  fin_beq_false hab, fin_beq_false (Ne.symm hbc), bool_and_false]
  cases (a == i) <;> cases (c == j) <;> rfl

theorem bracket_F_adj {N : Nat} (a b c i j : Fin N) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    bracket (F a b) (F b c) i j = F a c i j := by
  unfold bracket matSub
  have hrev : matMul (F b c) (F a b) i j = matMul (F a b) (F b c) j i := by
    unfold matMul; apply sumNat_congr; intro m hm
    rw [dif_pos hm, dif_pos hm, F_skew b c i ⟨m, hm⟩, F_skew a b ⟨m, hm⟩ j, Int.neg_mul_neg, Int.mul_comm]
  rw [hrev, matMul_F_adj a b c i j hab hbc hac, matMul_F_adj a b c j i hab hbc hac]
  unfold F; rw [fin_bne_true hac]
  by_cases hai : a = i <;> by_cases hcj : c = j <;> by_cases hci : c = i <;> by_cases haj : a = j
  all_goals try (subst hai)
  all_goals try (subst hcj)
  all_goals try (subst hci)
  all_goals try (subst haj)
  all_goals simp_all [fin_beq_true, fin_beq_false, bool_and_false, b2i]
  all_goals omega



end EvenClifford01a
