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

def wordMask (n : Nat) (a : Bool) (r : Fin (halfDim n)) : Nat :=
  if a then (2 ^ n - 1) - (r.val + 1) else r.val + 1

theorem wordMask_bounds {n : Nat} (hn : 2 ≤ n) (a : Bool) (r : Fin (halfDim n)) :
    1 ≤ wordMask n a r ∧ wordMask n a r ≤ workDim n := by
  have hr := r.isLt
  unfold halfDim workDim wordMask at *
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ k => rw [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm]
  have h1 : 1 ≤ n - 1 := by omega
  have h2 : 2 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) h1
  cases a <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

theorem wordMask_not {n : Nat} (hn : 2 ≤ n) (a : Bool) (r : Fin (halfDim n)) :
    wordMask n (!a) r = (2 ^ n - 1) - wordMask n a r := by
  have hb := (wordMask_bounds hn a r).2
  unfold workDim wordMask at *
  cases a <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] <;> omega

end OddTheorem1
