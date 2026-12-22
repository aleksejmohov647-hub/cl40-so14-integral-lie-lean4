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

theorem liftG_mul (u v : Int × Int) :
    liftG (K := K) (OddPhase.mul u v) = gMul (liftG u) (liftG v) := by
  apply Prod.ext <;> dsimp only [liftG, OddPhase.mul, gMul] <;> grind

theorem liftG_conj (u : Int × Int) :
    liftG (K := K) (OddPhase.conj u) = gConj (liftG u) := by
  apply Prod.ext <;> dsimp only [liftG, OddPhase.conj, gConj] <;> grind

theorem slot_injective {m : Nat} {a b : Bool} {r c : Fin m}
    (h : slot a r = slot b c) : a = b ∧ r = c := by
  have hv := congrArg Fin.val h
  cases a <;> cases b <;> simp only [slot, ite_true, ite_false] at hv <;>
    first | exact ⟨rfl, Fin.ext (by omega)⟩ | (have := r.isLt; have := c.isLt; omega)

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
    rw [ha, hr]; rfl
  · have ha : unslotA row = true := decide_eq_true (by omega)
    have hr : unslotR row = ⟨row.val - m, by have := row.isLt; omega⟩ := dite_eq_right h
    rw [ha, hr]; simp only [slot, ite_true]; have := row.isLt; omega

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

end OddScalar
