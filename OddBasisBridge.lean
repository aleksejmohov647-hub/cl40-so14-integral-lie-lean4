-- OddTheorem1_Standalone.lean | Блок 1 (финал, 54 строки)
namespace OddTheorem1

def halfDim (n : Nat) : Nat := 2 ^ (n - 1) - 1
def workDim (n : Nat) : Nat := 2 ^ n - 2

theorem workDim_eq_add_halfDim {n : Nat} (hn : 1 ≤ n) :
    workDim n = halfDim n + halfDim n := by
  unfold workDim halfDim
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ k => rw [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm]
  have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
  omega

theorem halfDim_pos_of_ge_three {n : Nat} (hn : 3 ≤ n) : 1 ≤ halfDim n := by
  unfold halfDim
  have h4 : 4 ≤ 2 ^ (n - 1) := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

def volumeEps (n : Nat) : Int :=
  if (n * (n - 1) / 2) % 2 = 0 then -1 else 1

theorem volumeEps_mod4_three {n : Nat} (h : n % 4 = 3) : volumeEps n = 1 := by
  unfold volumeEps
  have hmul : n * (n - 1) = 2 * ((4 * (n / 4) + 3) * (2 * (n / 4) + 1)) := by
    have hn : n = 4 * (n / 4) + 3 := by omega
    have hsub : n - 1 = 2 * (2 * (n / 4) + 1) := by omega
    calc n * (n - 1)
        = (4 * (n / 4) + 3) * (2 * (2 * (n / 4) + 1)) := by congr 1
      _ = 2 * ((4 * (n / 4) + 3) * (2 * (n / 4) + 1)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (4 * (n / 4) + 3) 2, Nat.mul_assoc]
  have hdiv : n * (n - 1) / 2 = (4 * (n / 4) + 3) * (2 * (n / 4) + 1) := by
    rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
  have ha : (4 * (n / 4) + 3) % 2 = 1 := by omega
  have hb : (2 * (n / 4) + 1) % 2 = 1 := by omega
  have hodd : (n * (n - 1) / 2) % 2 = 1 := by rw [hdiv, Nat.mul_mod, ha, hb]
  simp [hodd]

theorem volumeEps_mod4_one {n : Nat} (h : n % 4 = 1) : volumeEps n = -1 := by
  unfold volumeEps
  have hsub : n - 1 = 2 * (2 * (n / 4)) := by omega
  have hdiv : n * (n - 1) / 2 = n * (2 * (n / 4)) := by
    rw [hsub, ← Nat.mul_assoc, Nat.mul_comm n 2, Nat.mul_assoc,
        Nat.mul_div_cancel_left _ (by omega)]
  have hb : (2 * (n / 4)) % 2 = 0 := by omega
  have heven : (n * (n - 1) / 2) % 2 = 0 := by rw [hdiv, Nat.mul_mod, hb]; rfl
  simp [heven]

theorem volumeEps_unit {n : Nat} (hn : 3 ≤ n) (hodd : n % 2 = 1) :
    volumeEps n = 1 ∨ volumeEps n = -1 := by
  have _ := hn
  rcases (by omega : n % 4 = 3 ∨ n % 4 = 1) with h3 | h1
  · exact Or.inl (volumeEps_mod4_three h3)
  · exact Or.inr (volumeEps_mod4_one h1)

namespace OddTheorem1

def wordMask (n : Nat) (a : Bool) (r : Fin (halfDim n)) : Nat :=
  cond a ((2 ^ n - 1) - (r.val + 1)) (r.val + 1)

theorem wordMask_bounds {n : Nat} (hn : 2 ≤ n) (a : Bool) (r : Fin (halfDim n)) :
    1 ≤ wordMask n a r ∧ wordMask n a r ≤ workDim n := by
  have hr : r.val < 2 ^ (n - 1) - 1 := r.isLt
  unfold workDim
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ k => rw [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm]
  have hpow2 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    have hk : n - 1 = (n - 2) + 1 := by omega
    rw [hk, Nat.pow_succ, Nat.mul_comm]
  have hpos : 1 ≤ 2 ^ (n - 2) := Nat.one_le_two_pow
  cases a
  · change 1 ≤ r.val + 1 ∧ r.val + 1 ≤ 2 ^ n - 2; omega
  · change 1 ≤ (2 ^ n - 1) - (r.val + 1) ∧ (2 ^ n - 1) - (r.val + 1) ≤ 2 ^ n - 2; omega

end OddTheorem1
namespace OddTheorem1

theorem wordMask_not {n : Nat} (hn : 2 ≤ n) (a : Bool) (r : Fin (halfDim n)) :
    wordMask n (!a) r = (2 ^ n - 1) - wordMask n a r := by
  cases a with
  | false => rfl
  | true =>
      have hb := (wordMask_bounds hn false r).2
      change r.val + 1 ≤ 2 ^ n - 2 at hb
      change r.val + 1 = (2 ^ n - 1) - ((2 ^ n - 1) - (r.val + 1))
      omega

end OddTheorem1
namespace OddTheorem1

private theorem two_mul_succ_lt_pow {n : Nat} (r : Fin (halfDim n)) :
    2 * (r.val + 1) ≤ 2 ^ n - 2 := by
  have hr : r.val < 2 ^ (n - 1) - 1 := r.isLt
  cases n with
  | zero => change r.val < 0 at hr; omega
  | succ k =>
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hk : r.val < 2 ^ k - 1 := hr
      omega

theorem wordMask_inj {n : Nat} {a b : Bool} {r c : Fin (halfDim n)}
    (h : wordMask n a r = wordMask n b c) : a = b ∧ r = c := by
  cases a <;> cases b
  · change r.val + 1 = c.val + 1 at h
    exact ⟨rfl, Fin.ext (by omega)⟩
  · have hr := two_mul_succ_lt_pow r; have hc := two_mul_succ_lt_pow c
    change r.val + 1 = (2 ^ n - 1) - (c.val + 1) at h; omega
  · have hr := two_mul_succ_lt_pow r; have hc := two_mul_succ_lt_pow c
    change (2 ^ n - 1) - (r.val + 1) = c.val + 1 at h; omega
  · have hr := two_mul_succ_lt_pow r; have hc := two_mul_succ_lt_pow c
    change (2 ^ n - 1) - (r.val + 1) = (2 ^ n - 1) - (c.val + 1) at h
    exact ⟨rfl, Fin.ext (by omega)⟩

end OddTheorem1

namespace OddTheorem1

def unmaskA (n : Nat) (x : Fin (workDim n)) : Bool :=
  decide (halfDim n < x.val + 1)

def unmaskR (n : Nat) (x : Fin (workDim n)) : Fin (halfDim n) :=
  if h : x.val + 1 ≤ halfDim n then
    ⟨x.val, by omega⟩
  else
    ⟨(2 ^ n - 1) - (x.val + 1) - 1, by
      have hx : x.val < 2 ^ n - 2 := x.isLt
      unfold halfDim at h ⊢
      have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
        cases n with
        | zero => change x.val < 0 at hx; omega
        | succ k => rw [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm]
      omega⟩

theorem wordMask_unmask {n : Nat} (x : Fin (workDim n)) :
    wordMask n (unmaskA n x) (unmaskR n x) = x.val + 1 := by
  by_cases h : x.val + 1 ≤ halfDim n
  · have ha : unmaskA n x = false := decide_eq_false (by omega)
    unfold unmaskR; rw [ha, dif_pos h]; rfl
  · have ha : unmaskA n x = true := decide_eq_true (by omega)
    unfold unmaskR; rw [ha, dif_neg h]
    change (2 ^ n - 1) - ((2 ^ n - 1) - (x.val + 1) - 1 + 1) = x.val + 1
    have hx : x.val < 2 ^ n - 2 := x.isLt
    omega

theorem unmask_wordMask {n : Nat} (hn : 2 ≤ n) (a : Bool) (r : Fin (halfDim n)) :
    let x : Fin (workDim n) :=
      ⟨wordMask n a r - 1, by have hb := wordMask_bounds hn a r; unfold workDim at hb ⊢; omega⟩
    unmaskA n x = a ∧ unmaskR n x = r := by
  intro x
  have hb : 1 ≤ wordMask n a r := (wordMask_bounds hn a r).1
  apply wordMask_inj
  rw [wordMask_unmask]
  change wordMask n a r - 1 + 1 = wordMask n a r
  omega

abbrev GaussInt := Int × Int

def gZero : GaussInt := (0, 0)
def gOne : GaussInt := (1, 0)
def gI : GaussInt := (0, 1)
def gAdd (z w : GaussInt) : GaussInt := (z.1 + w.1, z.2 + w.2)
def gSub (z w : GaussInt) : GaussInt := (z.1 - w.1, z.2 - w.2)
def gConj (z : GaussInt) : GaussInt := (z.1, -z.2)

def gMul (z w : GaussInt) : GaussInt :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

def gScaleInt (k : Int) (z : GaussInt) : GaussInt := (k * z.1, k * z.2)

theorem gMul_gConj_unit {s : Int} (hs : s * s = 1) (u : GaussInt)
    (hu : u = (s, 0) ∨ u = (0, s)) :
    gMul u (gConj u) = gOne := by
  rcases hu with rfl | rfl <;>
    dsimp only [gMul, gConj, gOne] <;>
    apply Prod.ext <;> dsimp only <;>
    (repeat rw [Int.mul_neg]) <;> (repeat rw [Int.neg_mul]) <;> omega

theorem gConj_gMul_unit {s : Int} (hs : s * s = 1) (u : GaussInt)
    (hu : u = (s, 0) ∨ u = (0, s)) :
    gMul (gConj u) u = gOne := by
  rcases hu with rfl | rfl <;>
    dsimp only [gMul, gConj, gOne] <;>
    apply Prod.ext <;> dsimp only <;>
    (repeat rw [Int.mul_neg]) <;> (repeat rw [Int.neg_mul]) <;> omega

def popcountBits : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, w => popcountBits k w + cond (w.testBit k) 1 0

def basisWeight (n : Nat) (a : Bool) (r : Fin (halfDim n)) : Int :=
  cond ((popcountBits n (wordMask n a r) / 2) % 2 == 0) 1 (-1)

theorem basisWeight_sq (n : Nat) (a : Bool) (r : Fin (halfDim n)) :
    basisWeight n a r * basisWeight n a r = 1 := by
  unfold basisWeight
  cases ((popcountBits n (wordMask n a r) / 2) % 2 == 0) <;> rfl

def basisPhase (n : Nat) (a : Bool) (r : Fin (halfDim n)) : GaussInt :=
  cond a (0, basisWeight n a r) (basisWeight n a r, 0)

theorem basisPhase_unit (n : Nat) (a : Bool) (r : Fin (halfDim n)) :
    basisPhase n a r = (basisWeight n a r, 0) ∨
    basisPhase n a r = (0, basisWeight n a r) := by
  cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem basisPhase_mul_conj (n : Nat) (a : Bool) (r : Fin (halfDim n)) :
    gMul (basisPhase n a r) (gConj (basisPhase n a r)) = gOne :=
  gMul_gConj_unit (basisWeight_sq n a r) (basisPhase n a r) (basisPhase_unit n a r)

def slotIdx {m : Nat} (a : Bool) (r : Fin m) : Fin (m + m) :=
  if a then ⟨m + r.val, by omega⟩ else ⟨r.val, by omega⟩

theorem slotIdx_inj {m : Nat} {a b : Bool} {r c : Fin m}
    (h : slotIdx a r = slotIdx b c) : a = b ∧ r = c := by
  have hv := congrArg Fin.val h
  cases a <;> cases b <;> simp only [slotIdx, ↓reduceIte, Bool.false_eq_true] at hv
  · exact ⟨rfl, Fin.ext hv⟩
  · have := r.isLt; omega
  · have := c.isLt; omega
  · exact ⟨rfl, Fin.ext (by omega)⟩

def unslotA {m : Nat} (i : Fin (m + m)) : Bool := decide (m ≤ i.val)

def unslotR {m : Nat} (i : Fin (m + m)) : Fin m :=
  if h : i.val < m then ⟨i.val, h⟩
  else ⟨i.val - m, by have := i.isLt; omega⟩

theorem slotIdx_unslot {m : Nat} (i : Fin (m + m)) :
    slotIdx (unslotA i) (unslotR i) = i := by
  apply Fin.ext
  by_cases h : i.val < m
  · have ha : unslotA i = false := decide_eq_false (by omega)
    have hr : unslotR i = ⟨i.val, h⟩ := dif_pos h
    rw [ha, hr]; simp [slotIdx]
  · have ha : unslotA i = true := decide_eq_true (by omega)
    have hr : unslotR i = ⟨i.val - m, by have := i.isLt; omega⟩ := dif_neg h
    rw [ha, hr]; simp [slotIdx]; have := i.isLt; omega

theorem unslot_slotIdx {m : Nat} (a : Bool) (r : Fin m) :
    unslotA (slotIdx a r) = a ∧ unslotR (slotIdx a r) = r :=
  slotIdx_inj (slotIdx_unslot (slotIdx a r))

def basisU (n : Nat) (i : Fin (halfDim n + halfDim n)) (x : Fin (workDim n)) : GaussInt :=
  cond (wordMask n (unslotA i) (unslotR i) == x.val + 1)
       (basisPhase n (unslotA i) (unslotR i)) gZero

def basisUStar (n : Nat) (x : Fin (workDim n)) (i : Fin (halfDim n + halfDim n)) : GaussInt :=
  gConj (basisU n i x)

theorem basisU_slot (n : Nat) (a : Bool) (r : Fin (halfDim n)) (x : Fin (workDim n)) :
    basisU n (slotIdx a r) x = cond (wordMask n a r == x.val + 1) (basisPhase n a r) gZero := by
  unfold basisU
  rw [(unslot_slotIdx a r).1, (unslot_slotIdx a r).2]

theorem basisUStar_slot (n : Nat) (a : Bool) (r : Fin (halfDim n)) (x : Fin (workDim n)) :
    basisUStar n x (slotIdx a r) =
      cond (wordMask n a r == x.val + 1) (gConj (basisPhase n a r)) gZero := by
  unfold basisUStar
  rw [basisU_slot]
  cases (wordMask n a r == x.val + 1) <;> rfl
theorem basisU_UStar_offdiag (n : Nat) {a b : Bool} {r c : Fin (halfDim n)}
    (hne : a ≠ b ∨ r ≠ c) (x : Fin (workDim n)) :
    gMul (basisU n (slotIdx a r) x) (basisUStar n x (slotIdx b c)) = gZero := by
  rw [basisU_slot, basisUStar_slot]
  cases h1 : (wordMask n a r == x.val + 1)
  · dsimp only [cond, gMul, gZero]; apply Prod.ext <;> dsimp only <;> omega
  · cases h2 : (wordMask n b c == x.val + 1)
    · dsimp only [cond, gMul, gZero]; apply Prod.ext <;> dsimp only <;> omega
    · exfalso
      have heq1 : wordMask n a r = x.val + 1 := eq_of_beq h1
      have heq2 : wordMask n b c = x.val + 1 := eq_of_beq h2
      have ⟨ha, hr⟩ := wordMask_inj (heq1.trans heq2.symm)
      rcases hne with hneA | hneR
      · exact hneA ha
      · exact hneR hr


theorem basisU_UStar_diag (n : Nat) (a : Bool) (r : Fin (halfDim n)) (x : Fin (workDim n)) :
    gMul (basisU n (slotIdx a r) x) (basisUStar n x (slotIdx a r)) =
      cond (wordMask n a r == x.val + 1) gOne gZero := by
  rw [basisU_slot, basisUStar_slot]
  cases h : (wordMask n a r == x.val + 1)
  · dsimp only [cond, gMul, gZero]; apply Prod.ext <;> dsimp only <;> omega
  · dsimp only [cond]; exact basisPhase_mul_conj n a r

def sumGauss : Nat → (Nat → GaussInt) → GaussInt
  | 0, _ => gZero
  | k + 1, f => gAdd (sumGauss k f) (f k)

def matMulG {p q r : Nat} (A : Fin p → Fin q → GaussInt) (B : Fin q → Fin r → GaussInt) :
    Fin p → Fin r → GaussInt :=
  fun i j => sumGauss q (fun k => if hk : k < q then gMul (A i ⟨k, hk⟩) (B ⟨k, hk⟩ j) else gZero)

def matIdG (p : Nat) : Fin p → Fin p → GaussInt :=
  fun i j => cond (i.val == j.val) gOne gZero

private theorem sumGauss_zero : ∀ k : Nat, sumGauss k (fun _ => gZero) = gZero
  | 0 => rfl
  | k + 1 => by
      dsimp only [sumGauss]
      rw [sumGauss_zero k]
      rfl


theorem sumGauss_single : ∀ (k idx : Nat) (hk : idx < k) (v : GaussInt),
    sumGauss k (fun t => cond (idx == t) v gZero) = v := by
  intro k
  induction k with
  | zero => intro _ hk _; omega
  | succ m ih =>
      intro idx hk v
      dsimp only [sumGauss]
      by_cases heq : idx = m
      · have _ := ih
        subst m
        have hprev : ∀ s, s ≤ idx →
            sumGauss s (fun t => cond (idx == t) v gZero) = gZero := by
          intro s hs
          induction s with
          | zero => rfl
          | succ t iht =>
              dsimp only [sumGauss]; rw [iht (by omega)]
              have hne : (idx == t) = false := beq_eq_false_iff_ne.mpr (by omega)
              rw [hne]; rfl
        have hself : (idx == idx) = true := beq_iff_eq.mpr rfl
        rw [hprev idx (Nat.le_refl idx), hself]
        dsimp only [cond, gAdd, gZero]; apply Prod.ext <;> dsimp only <;> omega
      · have hne : (idx == m) = false := beq_eq_false_iff_ne.mpr heq
        rw [ih idx (by omega) v, hne]
        dsimp only [cond, gAdd, gZero]; apply Prod.ext <;> dsimp only <;> omega

theorem matMulG_U_UStar_diag {n : Nat} (hn : 2 ≤ n) (a : Bool) (r : Fin (halfDim n)) :
    matMulG (basisU n) (basisUStar n) (slotIdx a r) (slotIdx a r) = gOne := by
  unfold matMulG
  have hb := wordMask_bounds hn a r
  unfold workDim at hb
  have hidx : wordMask n a r - 1 < workDim n := by unfold workDim; omega
  have hfn :
      (fun k => if hk : k < workDim n then
        gMul (basisU n (slotIdx a r) ⟨k, hk⟩) (basisUStar n ⟨k, hk⟩ (slotIdx a r))
        else gZero) =
      (fun k => cond (wordMask n a r - 1 == k) gOne gZero) := by
    funext k
    by_cases hk : k < workDim n
    · rw [dif_pos hk, basisU_UStar_diag]
      by_cases hkm : wordMask n a r = k + 1
      · have hb1 : (wordMask n a r == k + 1) = true := beq_iff_eq.mpr hkm
        have hb2 : (wordMask n a r - 1 == k) = true := beq_iff_eq.mpr (by omega)
        rw [hb1, hb2]
      · have hb1 : (wordMask n a r == k + 1) = false := beq_eq_false_iff_ne.mpr hkm
        have hb2 : (wordMask n a r - 1 == k) = false := beq_eq_false_iff_ne.mpr (by omega)
        rw [hb1, hb2]
    · rw [dif_neg hk]; unfold workDim at hk
      have hb2 : (wordMask n a r - 1 == k) = false := beq_eq_false_iff_ne.mpr (by omega)
      rw [hb2]; rfl
  rw [hfn]
  exact sumGauss_single (workDim n) (wordMask n a r - 1) hidx gOne


theorem matMulG_U_UStar {n : Nat} (hn : 2 ≤ n) :
    matMulG (basisU n) (basisUStar n) = matIdG (halfDim n + halfDim n) := by
  funext i j
  obtain ⟨a, r, rfl⟩ : ∃ a r, slotIdx a r = i := ⟨unslotA i, unslotR i, slotIdx_unslot i⟩
  obtain ⟨b, c, rfl⟩ : ∃ b c, slotIdx b c = j := ⟨unslotA j, unslotR j, slotIdx_unslot j⟩
  by_cases hij : slotIdx a r = slotIdx b c
  · rw [hij, matMulG_U_UStar_diag hn]
    unfold matIdG
    have hbeq : ((slotIdx b c).val == (slotIdx b c).val) = true := beq_iff_eq.mpr rfl
    rw [hbeq]; rfl
  · unfold matMulG matIdG
    have hval_ne : (slotIdx a r).val ≠ (slotIdx b c).val := fun h => hij (Fin.ext h)
    rw [beq_eq_false_iff_ne.mpr hval_ne]; dsimp only [cond]
    have hne : a ≠ b ∨ r ≠ c := by
      by_cases ha : a = b
      · right; intro hr; exact hij (by rw [ha, hr])
      · left; exact ha
    have hfn :
        (fun k => if hk : k < workDim n then
          gMul (basisU n (slotIdx a r) ⟨k, hk⟩) (basisUStar n ⟨k, hk⟩ (slotIdx b c))
          else gZero) = fun _ => gZero := by
      funext k
      by_cases hk : k < workDim n
      · rw [dif_pos hk]; exact basisU_UStar_offdiag n hne ⟨k, hk⟩
      · rw [dif_neg hk]
    rw [hfn]
    exact sumGauss_zero (workDim n)

theorem matMulG_id_right {p q : Nat} (A : Fin p → Fin q → GaussInt) :
    matMulG A (matIdG q) = A := by
  funext i j
  unfold matMulG matIdG
  have hfn :
      (fun k => if hk : k < q then gMul (A i ⟨k, hk⟩) (cond (k == j.val) gOne gZero) else gZero) =
      (fun k => cond (j.val == k) (A i j) gZero) := by
    funext k
    by_cases hk : k < q
    · rw [dif_pos hk]
      by_cases hkj : k = j.val
      · subst k
        have hj : (⟨j.val, hk⟩ : Fin q) = j := Fin.ext rfl
        rw [hj, beq_iff_eq.mpr rfl]
        dsimp only [cond, gMul, gOne]; apply Prod.ext <;> dsimp only <;> omega
      · rw [beq_eq_false_iff_ne.mpr hkj, beq_eq_false_iff_ne.mpr (Ne.symm hkj)]
        dsimp only [cond, gMul, gZero]; apply Prod.ext <;> dsimp only <;> omega
    · rw [dif_neg hk]
      have hjne : j.val ≠ k := by have := j.isLt; omega
      rw [beq_eq_false_iff_ne.mpr hjne]; rfl
  rw [hfn]
  exact sumGauss_single q j.val j.isLt (A i j)

def conjByU (n : Nat) (M : Fin (workDim n) → Fin (workDim n) → GaussInt) :
    Fin (halfDim n + halfDim n) → Fin (halfDim n + halfDim n) → GaussInt :=
  matMulG (matMulG (basisU n) M) (basisUStar n)

theorem conjByU_id {n : Nat} (hn : 2 ≤ n) :
    conjByU n (matIdG (workDim n)) = matIdG (halfDim n + halfDim n) := by
  unfold conjByU
  rw [matMulG_id_right, matMulG_U_UStar hn]

def targetLieDim (n : Nat) : Option Nat :=
  if 3 ≤ n ∧ n % 2 = 1 then
    let m := halfDim n
    some (cond (n % 4 == 3) (m * (m - 1)) (m * m - 1))
  else
    none

theorem odd_lie_dim_benchmarks :
    targetLieDim 3 = some 6 ∧
    targetLieDim 5 = some 224 ∧
    targetLieDim 7 = some 3906 ∧
    targetLieDim 1 = none ∧
    targetLieDim 4 = none := by
  decide

end OddTheorem1

#print axioms OddTheorem1.volumeEps_unit
#print axioms OddTheorem1.wordMask_inj
#print axioms OddTheorem1.wordMask_unmask
#print axioms OddTheorem1.unmask_wordMask
#print axioms OddTheorem1.matMulG_U_UStar
#print axioms OddTheorem1.conjByU_id
#print axioms OddTheorem1.odd_lie_dim_benchmarks



