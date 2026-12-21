import OddBranchMaps

/-!
Explicit matrix characterization of `OddScalar.Target K m s`:
- `s = true`  (`n = 3 mod 4`): pairs `(P, Q)` with `Pᵀ = -P` and `Qᵀ = -Q`.
- `s = false` (`n = 1 mod 4`): pairs `(H, D)` with `Hᵀ = -H`, `Dᵀ = D`, and `tr(D) = 0`.
Block 1: elementary units `eUnit`, `skewUnit`, `symUnit`, `diagDiff` and trace laws.
-/
namespace OddScalar
open CliffordOdd CliffordOddStep19 OddTransfer Lean.Grind
attribute [local instance] Ring.intCast
variable {K : Type} [CommRing K] {m : Nat}

def isSkewK (A : MatrixK K m) : Prop := ∀ i j : Fin m, A j i = -A i j
def isSymK (A : MatrixK K m) : Prop := ∀ i j : Fin m, A j i = A i j
def traceK (A : MatrixK K m) : K :=
  total m (fun k => if h : k < m then A ⟨k, h⟩ ⟨k, h⟩ else 0)

def targetCond (s : Bool) (Z : PairK K m) : Prop :=
  if s then isSkewK Z.1 ∧ isSkewK Z.2
  else isSkewK Z.1 ∧ isSymK Z.2 ∧ traceK Z.2 = 0

def eUnit (i j : Fin m) : Mat m :=
  fun r c => if r = i ∧ c = j then 1 else 0

def skewUnit (i j : Fin m) : Mat m :=
  fun r c => eUnit i j r c - eUnit j i r c

def symUnit (i j : Fin m) : Mat m :=
  fun r c => eUnit i j r c + eUnit j i r c

def diagDiff (i0 i : Fin m) : Mat m :=
  fun r c => eUnit i i r c - eUnit i0 i0 r c

theorem skewUnit_isSkew (i j : Fin m) : IsSkew (skewUnit i j) := by
  intro r c
  unfold skewUnit eUnit
  have h1 : (c = i ∧ r = j) = (r = j ∧ c = i) := propext And.comm
  have h2 : (c = j ∧ r = i) = (r = i ∧ c = j) := propext And.comm
  simp only [h1, h2]
  omega

theorem symUnit_sym (i j r c : Fin m) : symUnit i j c r = symUnit i j r c := by
  unfold symUnit eUnit
  have h1 : (c = i ∧ r = j) = (r = j ∧ c = i) := propext And.comm
  have h2 : (c = j ∧ r = i) = (r = i ∧ c = j) := propext And.comm
  simp only [h1, h2]
  omega

theorem diagDiff_sym (i0 i r c : Fin m) :
    diagDiff i0 i c r = diagDiff i0 i r c := by
  unfold diagDiff eUnit
  have h1 : (c = i ∧ r = i) = (r = i ∧ c = i) := propext And.comm
  have h2 : (c = i0 ∧ r = i0) = (r = i0 ∧ c = i0) := propext And.comm
  simp only [h1, h2]

private theorem total_eUnit_diag (i j : Fin m) :
    traceK (liftM K (eUnit i j)) = if i = j then 1 else 0 := by
  unfold traceK
  have hsum : ∀ k, k ≤ m →
      total k (fun t => if h : t < m then liftM K (eUnit i j) ⟨t, h⟩ ⟨t, h⟩ else 0) =
      if i = j ∧ i.val < k then (1 : K) else 0 := by
    intro k hk
    induction k with
    | zero => simp [total]
    | succ r ih =>
      rw [total, ih (by omega)]
      have hr : r < m := by omega
      simp only [hr, dite_true, liftM, eUnit, Fin.ext_iff]
      by_cases h1 : i = j <;> by_cases h2 : r = i.val <;>
        simp_all <;> grind
  simpa [i.isLt] using hsum m (Nat.le_refl m)

theorem traceK_symUnit_of_ne {i j : Fin m} (hij : i ≠ j) :
    traceK (liftM K (symUnit i j)) = 0 := by
  have hji : j ≠ i := fun h => hij h.symm
  unfold traceK
  have hadd : ∀ k,
      total k (fun t => if h : t < m then liftM K (symUnit i j) ⟨t, h⟩ ⟨t, h⟩ else 0) =
      total k (fun t => if h : t < m then liftM K (eUnit i j) ⟨t, h⟩ ⟨t, h⟩ else 0) +
      total k (fun t => if h : t < m then liftM K (eUnit j i) ⟨t, h⟩ ⟨t, h⟩ else 0) := by
    intro k
    induction k with
    | zero => simp [total]; grind
    | succ r ih =>
      rw [total, total, total, ih]
      split <;> simp only [liftM, symUnit] <;> grind
  have hi := total_eUnit_diag (K := K) i j
  have hj := total_eUnit_diag (K := K) j i
  unfold traceK at hi hj
  rw [hadd m, hi, hj, if_neg hij, if_neg hji]
  grind

theorem traceK_diagDiff (i0 i : Fin m) :
    traceK (liftM K (diagDiff i0 i)) = 0 := by
  unfold traceK
  have hsub : ∀ k,
      total k (fun t => if h : t < m then liftM K (diagDiff i0 i) ⟨t, h⟩ ⟨t, h⟩ else 0) =
      total k (fun t => if h : t < m then liftM K (eUnit i i) ⟨t, h⟩ ⟨t, h⟩ else 0) -
      total k (fun t => if h : t < m then liftM K (eUnit i0 i0) ⟨t, h⟩ ⟨t, h⟩ else 0) := by
    intro k
    induction k with
    | zero => simp [total]; grind
    | succ r ih =>
      rw [total, total, total, ih]
      split <;> simp only [liftM, diagDiff] <;> grind
  have hi := total_eUnit_diag (K := K) i i
  have h0 := total_eUnit_diag (K := K) i0 i0
  unfold traceK at hi h0
  rw [hsub m, hi, h0, if_pos rfl, if_pos rfl]
  grind

end OddScalar
