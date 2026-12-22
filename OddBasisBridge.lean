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

theorem gConj_gMul (u v : GaussK K) :
    gConj (gMul u v) = gMul (gConj v) (gConj u) := by
  apply Prod.ext <;> dsimp only [gConj, gMul] <;> grind

theorem slot_injective {m : Nat} {a b : Bool} {r c : Fin m}
    (h : slot a r = slot b c) : a = b ∧ r = c := by
  have hv := congrArg Fin.val h
  cases a <;> cases b
  · simp only [slot, Bool.false_eq_true, ite_false] at hv
    exact ⟨rfl, Fin.ext hv⟩
  · simp only [slot, Bool.false_eq_true, ite_false, ite_true] at hv
    have := r.isLt; have := c.isLt; omega
  · simp only [slot, Bool.false_eq_true, ite_true, ite_false] at hv
    have := r.isLt; have := c.isLt; omega
  · simp only [slot, ite_true] at hv
    have := r.isLt; have := c.isLt; omega

end OddScalar
