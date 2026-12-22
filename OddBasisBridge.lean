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
      ⟨wordMask n a r - 1, by have := wordMask_bounds hn a r; unfold workDim; omega⟩
    unmaskA n x = a ∧ unmaskR n x = r := by
  intro x
  have hb : 1 ≤ wordMask n a r := (wordMask_bounds hn a r).1
  apply wordMask_inj
  rw [wordMask_unmask]
  change wordMask n a r - 1 + 1 = wordMask n a r
  omega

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

end OddTheorem1
