import OddTargetCharacterization

/-!
Final basis-change bridge for the odd-dimensional branches of Theorem 1:
transfers the explicit matrix characterization `OddScalar.target_iff_cond`
from the paired word basis `WordLie K n` back to the original compressed
Clifford multiplication generators `i * L_j`, `i * R_j` via the explicit
diagonal phase matrix and signed mask permutation.
-/
namespace OddScalar
open CliffordOdd CliffordOddStep19 OddMasks OddPhase OddTransfer Lean.Grind
attribute [local instance] Ring.intCast
variable {K : Type} [CommRing K]

abbrev GaussK (K : Type) := K × K

def gMul (u v : GaussK K) : GaussK K :=
  (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)

def gConj (u : GaussK K) : GaussK K := (u.1, -u.2)

def liftG (z : Int × Int) : GaussK K := (Int.cast z.1, Int.cast z.2)

private theorem liftG_mul (u v : Int × Int) :
    liftG (K := K) (OddPhase.mul u v) = gMul (liftG u) (liftG v) := by
  apply Prod.ext <;> dsimp only [liftG, OddPhase.mul, gMul] <;> grind

private theorem liftG_conj (u : Int × Int) :
    liftG (K := K) (OddPhase.conj u) = gConj (liftG u) := by
  apply Prod.ext <;> dsimp only [liftG, OddPhase.conj, gConj] <;> grind

private theorem gConj_gMul (u v : GaussK K) :
    gConj (gMul u v) = gMul (gConj v) (gConj u) := by
  apply Prod.ext <;> dsimp only [gConj, gMul] <;> grind

private theorem gMul_gConj (u : GaussK K) :
    gMul u (gConj u) = (u.1 * u.1 + u.2 * u.2, 0) := by
  apply Prod.ext <;> dsimp only [gMul, gConj] <;> grind

private theorem slot_false_val {m : Nat} (r : Fin m) : (slot false r).val = r.val := rfl

private theorem slot_true_val {m : Nat} (r : Fin m) : (slot true r).val = m + r.val := rfl

private theorem slot_injective {m : Nat} {a b : Bool} {r c : Fin m}
    (h : slot a r = slot b c) : a = b ∧ r = c := by
  have hv := congrArg Fin.val h
  cases a <;> cases b
  · rw [slot_false_val, slot_false_val] at hv
    exact ⟨rfl, Fin.ext hv⟩
  · rw [slot_false_val, slot_true_val] at hv
    have := r.isLt; omega
  · rw [slot_true_val, slot_false_val] at hv
    have := c.isLt; omega
  · rw [slot_true_val, slot_true_val] at hv
    exact ⟨rfl, Fin.ext (by omega)⟩

def unslotA {m : Nat} (row : Fin (m + m)) : Bool :=
  decide (m ≤ row.val)

def unslotR {m : Nat} (row : Fin (m + m)) : Fin m :=
  if h : row.val < m then ⟨row.val, h⟩
  else ⟨row.val - m, by have := row.isLt; omega⟩

theorem slot_unslot {m : Nat} (row : Fin (m + m)) :
    slot (unslotA row) (unslotR row) = row := by
  apply Fin.ext
  by_cases h : row.val < m
  · have ha : unslotA row = false := decide_eq_false (by omega)
    have hr : unslotR row = ⟨row.val, h⟩ := dite_eq_left h
    rw [ha, hr, slot_false_val]; rfl
  · have ha : unslotA row = true := decide_eq_true (by omega)
    have hr : unslotR row = ⟨row.val - m, by have := row.isLt; omega⟩ := dite_eq_right h
    rw [ha, hr, slot_true_val]; have := row.isLt; omega

theorem unslot_slot {m : Nat} (a : Bool) (r : Fin m) :
    unslotA (slot a r) = a ∧ unslotR (slot a r) = r :=
  slot_injective (slot_unslot (slot a r))

/-- Unitary basis-change matrix U indexing rows by paired slots `Fin ((2^d - 1) + (2^d - 1))`
    and columns by retained mask indices `x : Fin (2 ^ (d + 1) - 2)`. -/
def basisU (d : Nat) (row : Fin ((2 ^ d - 1) + (2 ^ d - 1)))
    (x : Fin (2 ^ (d + 1) - 2)) : GaussK K :=
  if word d (unslotA row) (unslotR row) = x.val + 1 then
    gMul (Int.cast (weight d (unslotA row) (unslotR row)), 0)
         (liftG (phase (d + 1) (x.val + 1)))
  else (0, 0)

def basisUStar (d : Nat) (x : Fin (2 ^ (d + 1) - 2))
    (row : Fin ((2 ^ d - 1) + (2 ^ d - 1))) : GaussK K :=
  gConj (basisU d row x)

theorem basisU_slot (d : Nat) (a : Bool) (r : Fin (2 ^ d - 1))
    (x : Fin (2 ^ (d + 1) - 2)) :
    basisU (K := K) d (slot a r) x =
      if word d a r = x.val + 1 then
        gMul (Int.cast (weight d a r), 0) (liftG (phase (d + 1) (x.val + 1)))
      else (0, 0) := by
  dsimp only [basisU]
  have ⟨ha, hr⟩ := unslot_slot a r
  rw [ha, hr]

theorem basisUStar_slot (d : Nat) (x : Fin (2 ^ (d + 1) - 2))
    (a : Bool) (r : Fin (2 ^ d - 1)) :
    basisUStar (K := K) d x (slot a r) =
      if word d a r = x.val + 1 then
        gMul (Int.cast (weight d a r), 0) (gConj (liftG (phase (d + 1) (x.val + 1))))
      else (0, 0) := by
  dsimp only [basisUStar]
  rw [basisU_slot]
  by_cases h : word d a r = x.val + 1
  · rw [ite_eq_left h, ite_eq_left h, gConj_gMul]
    apply Prod.ext <;> dsimp only [gConj, gMul] <;> grind
  · rw [ite_eq_right h, ite_eq_right h]
    apply Prod.ext <;> dsimp only [gConj] <;> grind

private theorem two_pow_pos (d : Nat) : 1 ≤ 2 ^ d :=
  Nat.one_le_two_pow

private theorem wordRow_hi_lt {d : Nat} (x : Fin (2 ^ (d + 1) - 2))
    (h : ¬ x.val + 1 < 2 ^ d) :
    2 ^ d * 2 - 2 - (x.val + 1) < 2 ^ d - 1 := by
  have hx := x.isLt
  rw [Nat.pow_succ] at hx
  have hp := two_pow_pos d
  omega

def wordRow (d : Nat) (x : Fin (2 ^ (d + 1) - 2)) :
    Fin ((2 ^ d - 1) + (2 ^ d - 1)) :=
  if h : x.val + 1 < 2 ^ d then
    slot false ⟨x.val, by omega⟩
  else
    slot true ⟨2 ^ d * 2 - 2 - (x.val + 1), wordRow_hi_lt x h⟩

-- === НАЧАЛО БЛОКА (вставлять после строки 132: slot true ...) ===
theorem word_wordRow (d : Nat) (x : Fin (2 ^ (d + 1) - 2)) :
    word d (unslotA (wordRow d x)) (unslotR (wordRow d x)) = x.val + 1 := by
  dsimp only [wordRow]
  by_cases h : x.val + 1 < 2 ^ d
  · rw [dite_eq_left h]
    have ⟨ha, hr⟩ := unslot_slot false (⟨x.val, by omega⟩ : Fin (2 ^ d - 1))
    rw [ha, hr]; rfl
  · rw [dite_eq_right h]
    have ⟨ha, hr⟩ := unslot_slot true
      (⟨2 ^ d * 2 - 2 - (x.val + 1), wordRow_hi_lt x h⟩ : Fin (2 ^ d - 1))
    rw [ha, hr, word_true]
    have hx : x.val < 2 ^ d * 2 - 2 := by
      have hlt := x.isLt
      rw [Nat.pow_succ] at hlt
      exact hlt
    have hstep : 2 ^ (d + 1) - 1 - (2 ^ d * 2 - 2 - (x.val + 1) + 1) =
        2 ^ d * 2 - 1 - (2 ^ d * 2 - 2 - (x.val + 1) + 1) :=
      congrArg (fun z => z - 1 - (2 ^ d * 2 - 2 - (x.val + 1) + 1)) (Nat.pow_succ 2 d)
    omega

theorem wordRow_slot (d : Nat) (a : Bool) (r : Fin (2 ^ d - 1))
    (x : Fin (2 ^ (d + 1) - 2)) :
    wordRow d x = slot a r ↔ word d a r = x.val + 1 := by
  constructor
  · intro h
    have hw := congrArg (fun row => word d (unslotA row) (unslotR row)) h
    rw [word_wordRow] at hw
    have ⟨ha, hr⟩ := unslot_slot a r
    rw [ha, hr] at hw; exact hw.symm
  · intro h
    have hw := word_wordRow d x
    have ⟨ha, hr⟩ := word_injective (h.trans hw.symm)
    have hrow := slot_unslot (wordRow d x)
    rw [← ha, ← hr] at hrow; exact hrow.symm

def gAdd (u v : GaussK K) : GaussK K := (u.1 + v.1, u.2 + v.2)
def gZero : GaussK K := (0, 0)
def gOne : GaussK K := (1, 0)

def matMulG {p q r : Nat} (A : Fin p → Fin q → GaussK K)
    (B : Fin q → Fin r → GaussK K) (i : Fin p) (j : Fin r) : GaussK K :=
  (total q (fun k => if hk : k < q then (gMul (A i ⟨k, hk⟩) (B ⟨k, hk⟩ j)).1 else 0),
   total q (fun k => if hk : k < q then (gMul (A i ⟨k, hk⟩) (B ⟨k, hk⟩ j)).2 else 0))

-- === НАЧАЛО ЗАМЕНЫ (от theorem basisU_mul_UStar_diag_entry до конца файла) ===
theorem basisU_mul_UStar_diag_entry (d : Nat) (a : Bool) (r : Fin (2 ^ d - 1))
    (k : Nat) (hk : k < 2 ^ (d + 1) - 2) :
    gMul (basisU (K := K) d (slot a r) ⟨k, hk⟩)
         (basisUStar (K := K) d ⟨k, hk⟩ (slot a r)) =
    if k = word d a r - 1 then gOne else gZero := by
  have hb := bounds d a r
  have hwsq : (Int.cast (weight d a r) : K) * (Int.cast (weight d a r) : K) = 1 := by
    rw [← Int.cast_mul, weight_sq]; simp
  rw [basisU_slot, basisUStar_slot]
  by_cases h : word d a r = k + 1
  · have hkidx : k = word d a r - 1 := by omega
    rw [ite_eq_left h, ite_eq_left h, ite_eq_left hkidx]
    dsimp only [phase]
    split <;>
      simp [gMul, gConj, gOne, liftG, Int.cast_neg, Int.cast_one] <;>
      apply Prod.ext <;> dsimp only [gOne] <;> grind
  · have hkidx : k ≠ word d a r - 1 := by omega
    rw [ite_eq_right h, ite_eq_right h, ite_eq_right hkidx]
    dsimp only [gMul, gZero]; apply Prod.ext <;> grind

end OddScalar
-- === КОНЕЦ БЛОКА ===
