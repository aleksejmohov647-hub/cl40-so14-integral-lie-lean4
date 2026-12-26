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

theorem eUnit_diag_int (i j t : Fin m) :
    eUnit i j t t = if i = j ∧ t = i then 1 else 0 := by
  unfold eUnit
  by_cases h1 : i = j
  · subst h1
    by_cases h2 : t = i
    · subst h2; rfl
    · rw [ite_eq_right (c := t = i ∧ t = i) (fun h => h2 h.1),
          ite_eq_right (c := i = i ∧ t = i) (fun h => h2 h.2)]
  · rw [ite_eq_right (c := t = i ∧ t = j) (fun h => h1 (h.1.symm.trans h.2)),
        ite_eq_right (c := i = j ∧ t = i) (fun h => h1 h.1)]

private theorem total_eUnit_diag (i j : Fin m) :
    traceK (liftM K (eUnit i j)) = if i = j then 1 else 0 := by
  unfold traceK
  have hsum : ∀ k, k ≤ m →
      total k (fun t => if h : t < m then liftM K (eUnit i j) ⟨t, h⟩ ⟨t, h⟩ else 0) =
      if i = j ∧ i.val < k then (1 : K) else 0 := by
    intro k hk
    induction k with
    | zero =>
      dsimp only [total]
      rw [ite_eq_right (c := i = j ∧ i.val < 0) (fun h => by have := h.2; omega)]
    | succ r ih =>
      rw [total, ih (by omega)]
      have hr : r < m := by omega
      rw [dite_eq_left hr]
      dsimp only [liftM]
      rw [eUnit_diag_int i j ⟨r, hr⟩]
      by_cases h1 : i = j
      · subst h1
        by_cases h2 : r = i.val
        · have heq : (⟨r, hr⟩ : Fin m) = i := Fin.ext h2
          rw [ite_eq_right (c := i = i ∧ i.val < r) (fun h => by have := h.2; omega),
              ite_eq_left (c := i = i ∧ (⟨r, hr⟩ : Fin m) = i) ⟨rfl, heq⟩,
              ite_eq_left (c := i = i ∧ i.val < r + 1) ⟨rfl, by omega⟩]
          grind
        · have hne : (⟨r, hr⟩ : Fin m) ≠ i := fun h => h2 (congrArg Fin.val h)
          rw [ite_eq_right (c := i = i ∧ (⟨r, hr⟩ : Fin m) = i) (fun h => hne h.2)]
          by_cases hlt : i.val < r
          · rw [ite_eq_left (c := i = i ∧ i.val < r) ⟨rfl, hlt⟩,
                ite_eq_left (c := i = i ∧ i.val < r + 1) ⟨rfl, by omega⟩]
            grind
          · rw [ite_eq_right (c := i = i ∧ i.val < r) (fun h => hlt h.2),
                ite_eq_right (c := i = i ∧ i.val < r + 1) (fun h => by have := h.2; omega)]
            grind
      · rw [ite_eq_right (c := i = j ∧ i.val < r) (fun h => h1 h.1),
            ite_eq_right (c := i = j ∧ (⟨r, hr⟩ : Fin m) = i) (fun h => h1 h.1),
            ite_eq_right (c := i = j ∧ i.val < r + 1) (fun h => h1 h.1)]
        grind
  have h := hsum m (Nat.le_refl m)
  by_cases hij : i = j
  · rw [h, ite_eq_left (c := i = j ∧ i.val < m) ⟨hij, i.isLt⟩,
        ite_eq_left (c := i = j) hij]
  · rw [h, ite_eq_right (c := i = j ∧ i.val < m) (fun hp => hij hp.1),
        ite_eq_right (c := i = j) hij]

theorem traceK_add (A B : MatrixK K m) :
    traceK (plus A B) = traceK A + traceK B := by
  unfold traceK plus
  have h : ∀ k,
      total k (fun t => if ht : t < m then A ⟨t, ht⟩ ⟨t, ht⟩ + B ⟨t, ht⟩ ⟨t, ht⟩ else 0) =
      total k (fun t => if ht : t < m then A ⟨t, ht⟩ ⟨t, ht⟩ else 0) +
      total k (fun t => if ht : t < m then B ⟨t, ht⟩ ⟨t, ht⟩ else 0) := by
    intro k
    induction k with
    | zero => dsimp only [total]; grind
    | succ r ih =>
      rw [total, total, total, ih]
      by_cases hr : r < m
      · rw [dite_eq_left hr, dite_eq_left hr, dite_eq_left hr]; grind
      · rw [dite_eq_right hr, dite_eq_right hr, dite_eq_right hr]; grind
  exact h m

theorem traceK_sub (A B : MatrixK K m) :
    traceK (fun r c => A r c - B r c) = traceK A - traceK B := by
  unfold traceK
  have h : ∀ k,
      total k (fun t => if ht : t < m then A ⟨t, ht⟩ ⟨t, ht⟩ - B ⟨t, ht⟩ ⟨t, ht⟩ else 0) =
      total k (fun t => if ht : t < m then A ⟨t, ht⟩ ⟨t, ht⟩ else 0) -
      total k (fun t => if ht : t < m then B ⟨t, ht⟩ ⟨t, ht⟩ else 0) := by
    intro k
    induction k with
    | zero => dsimp only [total]; grind
    | succ r ih =>
      rw [total, total, total, ih]
      by_cases hr : r < m
      · rw [dite_eq_left hr, dite_eq_left hr, dite_eq_left hr]; grind
      · rw [dite_eq_right hr, dite_eq_right hr, dite_eq_right hr]; grind
  exact h m

theorem traceK_symUnit_of_ne {i j : Fin m} (hij : i ≠ j) :
    traceK (liftM K (symUnit i j)) = 0 := by
  have hji : j ≠ i := fun h => hij h.symm
  have hi : traceK (liftM K (eUnit i j)) = 0 := by
    rw [total_eUnit_diag (K := K) i j, ite_eq_right (c := i = j) hij]
  have hj : traceK (liftM K (eUnit j i)) = 0 := by
    rw [total_eUnit_diag (K := K) j i, ite_eq_right (c := j = i) hji]
  have hEq : liftM K (symUnit i j) = plus (liftM K (eUnit i j)) (liftM K (eUnit j i)) := by
    funext r c; dsimp only [liftM, symUnit, plus]; grind
  rw [hEq, traceK_add, hi, hj]
  grind

theorem traceK_diagDiff (i0 i : Fin m) :
    traceK (liftM K (diagDiff i0 i)) = 0 := by
  have hdiag : ∀ t : Fin m, traceK (liftM K (eUnit t t)) = 1 := fun t => by
    rw [total_eUnit_diag (K := K) t t, ite_eq_left (c := t = t) rfl]
  have hEq : liftM K (diagDiff i0 i) =
      fun r c => liftM K (eUnit i i) r c - liftM K (eUnit i0 i0) r c := by
    funext r c; dsimp only [liftM, diagDiff]; grind
  rw [hEq, traceK_sub, hdiag i, hdiag i0]
  grind


theorem traceK_mul (c : K) (A : MatrixK K m) :
    traceK (scale c A) = c * traceK A := by
  unfold traceK scale
  have h : ∀ k,
      total k (fun t => if ht : t < m then c * A ⟨t, ht⟩ ⟨t, ht⟩ else 0) =
      c * total k (fun t => if ht : t < m then A ⟨t, ht⟩ ⟨t, ht⟩ else 0) := by
    intro k
    induction k with
    | zero => dsimp only [total]; grind
    | succ r ih =>
      rw [total, total, ih]
      by_cases hr : r < m
      · rw [dite_eq_left hr, dite_eq_left hr]; grind
      · rw [dite_eq_right hr, dite_eq_right hr]; grind
  exact h m

theorem traceK_liftM (D : Mat m) :
    traceK (liftM K D) = Int.cast (matTrace D) := by
  unfold traceK matTrace liftM
  have h : ∀ k,
      total k (fun t => if ht : t < m then (Int.cast (D ⟨t, ht⟩ ⟨t, ht⟩) : K) else 0) =
      Int.cast (sumFin k (fun t => if ht : t < m then D ⟨t, ht⟩ ⟨t, ht⟩ else 0)) := by
    intro k
    induction k with
    | zero => dsimp only [total, sumFin]; grind
    | succ r ih =>
      rw [total, sumFin, ih]
      by_cases hr : r < m
      · rw [dite_eq_left hr, dite_eq_left hr]; grind
      · rw [dite_eq_right hr, dite_eq_right hr]; grind
  exact h m

theorem traceK_zero_mat :
    traceK (fun _ _ : Fin m => (0 : K)) = 0 := by
  unfold traceK
  have h : ∀ k, total k (fun t => if _ : t < m then (0 : K) else 0) = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ r ih =>
      rw [total, ih]
      by_cases hr : r < m
      · rw [dite_eq_left hr]; grind
      · rw [dite_eq_right hr]; grind
  exact h m

private theorem intCast_neg_eq (x : Int) :
    (Int.cast (-x) : K) = -Int.cast x := by
  grind

theorem target_to_cond {s : Bool} {Z : PairK K m}
    (hz : Target K m s Z) : targetCond s Z := by
  induction hz with
  | zero =>
    cases s
    · dsimp only [targetCond, isSkewK, isSymK]
      refine ⟨fun _ _ => by grind, fun _ _ => by grind, traceK_zero_mat⟩
    · dsimp only [targetCond, isSkewK]
      exact ⟨fun _ _ => by grind, fun _ _ => by grind⟩
  | add _ _ u v =>
    cases s
    · dsimp only [targetCond, isSkewK, isSymK] at u v ⊢
      refine ⟨fun i j => ?_, fun i j => ?_, ?_⟩
      · dsimp only [addP, plus]; rw [u.1 i j, v.1 i j]; grind
      · dsimp only [addP, plus]; rw [u.2.1 i j, v.2.1 i j]
      · dsimp only [addP]
        rw [traceK_add, u.2.2, v.2.2]; grind
    · dsimp only [targetCond, isSkewK] at u v ⊢
      refine ⟨fun i j => ?_, fun i j => ?_⟩
      · dsimp only [addP, plus]; rw [u.1 i j, v.1 i j]; grind
      · dsimp only [addP, plus]; rw [u.2 i j, v.2 i j]; grind
  | smul c _ u =>
    cases s
    · dsimp only [targetCond, isSkewK, isSymK] at u ⊢
      refine ⟨fun i j => ?_, fun i j => ?_, ?_⟩
      · dsimp only [mulP, scale]; rw [u.1 i j]; grind
      · dsimp only [mulP, scale]; rw [u.2.1 i j]
      · dsimp only [mulP]
        rw [traceK_mul, u.2.2]; grind
    · dsimp only [targetCond, isSkewK] at u ⊢
      refine ⟨fun i j => ?_, fun i j => ?_⟩
      · dsimp only [mulP, scale]; rw [u.1 i j]; grind
      · dsimp only [mulP, scale]; rw [u.2 i j]; grind
    | base U V h =>
    cases s
    · dsimp only [targetCond, isSkewK, isSymK]
      change IsSkewHermitian ⟨U, V⟩ ∧ IsTracelessComplex ⟨U, V⟩ at h
      dsimp only [IsSkewHermitian, IsTracelessComplex, IsSkew] at h
      have hz : (Int.cast (0 : Int) : K) = 0 := by grind
      refine ⟨fun i j => ?_, fun i j => ?_, ?_⟩
      · dsimp only [liftM]; rw [h.1.1 i j]; exact intCast_neg_eq _
      · dsimp only [liftM]; rw [h.1.2 i j]
      · rw [traceK_liftM, h.2.2, hz]
    · dsimp only [targetCond, isSkewK]
      change IsSkew U ∧ IsSkew V at h
      refine ⟨fun i j => ?_, fun i j => ?_⟩
      · dsimp only [liftM]; rw [h.1 i j]; exact intCast_neg_eq _
      · dsimp only [liftM]; rw [h.2 i j]; exact intCast_neg_eq _

private theorem target_zero_right {s : Bool} {U : Mat m}
    (h : basisPair s U (fun _ _ => 0)) :
    Target K m s (liftM K U, fun _ _ => 0) := by
  have hz : liftM K (fun _ _ : Fin m => (0 : Int)) = fun _ _ => (0 : K) := by
    funext r c; dsimp only [liftM]; grind
  rw [← hz]; exact Target.base U (fun _ _ => 0) h

private theorem target_zero_left {s : Bool} {V : Mat m}
    (h : basisPair s (fun _ _ => 0) V) :
    Target K m s (fun _ _ => 0, liftM K V) := by
  have hz : liftM K (fun _ _ : Fin m => (0 : Int)) = fun _ _ => (0 : K) := by
    funext r c; dsimp only [liftM]; grind
  rw [← hz]; exact Target.base (fun _ _ => 0) V h

private theorem sumFin_zero_local : ∀ k, sumFin k (fun _ => (0 : Int)) = 0
  | 0 => rfl
  | k + 1 => by dsimp only [sumFin]; rw [sumFin_zero_local k]; omega

private theorem sumFin_eUnit_diag (a : Fin m) :
    ∀ k, k ≤ m →
      sumFin k (fun t => if ht : t < m then eUnit a a ⟨t, ht⟩ ⟨t, ht⟩ else 0) =
      if a.val < k then (1 : Int) else 0
  | 0, _ => by dsimp only [sumFin]; rw [ite_eq_right (c := a.val < 0) (fun h => by omega)]
  | r + 1, hk => by
      have hr : r < m := by omega
      rw [sumFin, sumFin_eUnit_diag a r (by omega), dite_eq_left hr, eUnit_diag_int]
      by_cases h2 : r = a.val
      · have heq : (⟨r, hr⟩ : Fin m) = a := Fin.ext h2
        rw [ite_eq_right (c := a.val < r) (fun h => by omega),
            ite_eq_left (c := a = a ∧ (⟨r, hr⟩ : Fin m) = a) ⟨rfl, heq⟩,
            ite_eq_left (c := a.val < r + 1) (by omega)]; omega
      · have hne : (⟨r, hr⟩ : Fin m) ≠ a := fun h => h2 (congrArg Fin.val h)
        rw [ite_eq_right (c := a = a ∧ (⟨r, hr⟩ : Fin m) = a) (fun h => hne h.2)]
        by_cases hlt : a.val < r
        · rw [ite_eq_left (c := a.val < r) hlt, ite_eq_left (c := a.val < r + 1) (by omega)]; omega
        · rw [ite_eq_right (c := a.val < r) hlt, ite_eq_right (c := a.val < r + 1) (fun h => by omega)]; omega

private theorem matTrace_symUnit_of_ne {i j : Fin m} (hij : i ≠ j) :
    matTrace (symUnit i j) = 0 := by
  unfold matTrace
  have hf : (fun t => if ht : t < m then symUnit i j ⟨t, ht⟩ ⟨t, ht⟩ else 0) = fun _ => 0 := by
    funext t
    by_cases ht : t < m
    · rw [dite_eq_left ht]; dsimp only [symUnit]
      rw [eUnit_diag_int, eUnit_diag_int,
          ite_eq_right (c := i = j ∧ (⟨t, ht⟩ : Fin m) = i) (fun h => hij h.1),
          ite_eq_right (c := j = i ∧ (⟨t, ht⟩ : Fin m) = j) (fun h => hij h.1.symm)]; omega
    · rw [dite_eq_right ht]
  rw [hf, sumFin_zero_local]

private theorem matTrace_diagDiff (i0 i : Fin m) :
    matTrace (diagDiff i0 i) = 0 := by
  unfold matTrace
  have hsub : ∀ k,
      sumFin k (fun t => if ht : t < m then diagDiff i0 i ⟨t, ht⟩ ⟨t, ht⟩ else 0) =
      sumFin k (fun t => if ht : t < m then eUnit i i ⟨t, ht⟩ ⟨t, ht⟩ else 0) -
      sumFin k (fun t => if ht : t < m then eUnit i0 i0 ⟨t, ht⟩ ⟨t, ht⟩ else 0) := by
    intro k
    induction k with
    | zero => rfl
    | succ r ih =>
      rw [sumFin, sumFin, sumFin, ih]
      by_cases hr : r < m
      · rw [dite_eq_left hr, dite_eq_left hr, dite_eq_left hr]; dsimp only [diagDiff]; omega
      · rw [dite_eq_right hr, dite_eq_right hr, dite_eq_right hr]; omega
  have hdiag : ∀ a : Fin m,
      sumFin m (fun t => if ht : t < m then eUnit a a ⟨t, ht⟩ ⟨t, ht⟩ else 0) = 1 := fun a => by
    rw [sumFin_eUnit_diag a m (Nat.le_refl m), ite_eq_left (c := a.val < m) a.isLt]
  rw [hsub m, hdiag i, hdiag i0]; omega

theorem skewUnit_mem_target_left (s : Bool) (i j : Fin m) :
    Target K m s (liftM K (skewUnit i j), fun _ _ => 0) := by
  apply target_zero_right
  cases s <;> simp only [basisPair, Bool.false_eq_true, ite_false, ite_true]
  · exact ⟨⟨skewUnit_isSkew i j, fun _ _ => rfl⟩,
      ⟨matTrace_isSkew (skewUnit_isSkew i j), matTrace_isSkew (fun _ _ => rfl)⟩⟩
  · exact ⟨skewUnit_isSkew i j, fun _ _ => rfl⟩

theorem skewUnit_mem_target_right (i j : Fin m) :
    Target K m true (fun _ _ => 0, liftM K (skewUnit i j)) := by
  apply target_zero_left
  simp only [basisPair, ite_true]
  exact ⟨fun _ _ => rfl, skewUnit_isSkew i j⟩

theorem symUnit_mem_target_right {i j : Fin m} (hij : i ≠ j) :
    Target K m false (fun _ _ => 0, liftM K (symUnit i j)) := by
  apply target_zero_left
  simp only [basisPair, Bool.false_eq_true, ite_false]
  exact ⟨⟨fun _ _ => rfl, symUnit_sym i j⟩,
    ⟨matTrace_isSkew (fun _ _ => rfl), matTrace_symUnit_of_ne hij⟩⟩

theorem diagDiff_mem_target_right (i0 i : Fin m) :
    Target K m false (fun _ _ => 0, liftM K (diagDiff i0 i)) := by
  apply target_zero_left
  simp only [basisPair, Bool.false_eq_true, ite_false]
  exact ⟨⟨fun _ _ => rfl, diagDiff_sym i0 i⟩,
    ⟨matTrace_isSkew (fun _ _ => rfl), matTrace_diagDiff i0 i⟩⟩

private theorem target_sum {s : Bool} {k : Nat} {f : Nat → PairK K m}
    (hf : ∀ t, t < k → Target K m s (f t)) :
    Target K m s
      (fun r c => total k (fun t => (f t).1 r c),
       fun r c => total k (fun t => (f t).2 r c)) := by
  induction k with
  | zero => exact Target.zero
  | succ n ih =>
    have hEq :
        addP
          (fun r c => total n (fun t => (f t).1 r c),
           fun r c => total n (fun t => (f t).2 r c))
          (f n) =
        (fun r c => total (n + 1) (fun t => (f t).1 r c),
         fun r c => total (n + 1) (fun t => (f t).2 r c)) := by
      apply Prod.ext <;> (funext r c; rfl)
    rw [← hEq]
    exact Target.add (ih (fun t ht => hf t (by omega))) (hf n (by omega))

private theorem target_double_sum {s : Bool} {k : Nat} {g : Nat → Nat → PairK K m}
    (hg : ∀ a b, a < k → b < k → Target K m s (g a b)) :
    Target K m s
      (fun r c => total k (fun a => total k (fun b => (g a b).1 r c)),
       fun r c => total k (fun a => total k (fun b => (g a b).2 r c))) :=
  target_sum (fun a ha => target_sum (fun b hb => hg a b ha hb))

private theorem total_eq_zero {k : Nat} {f : Nat → K}
    (h : ∀ t, t < k → f t = 0) : total k f = 0 := by
  induction k with
  | zero => rfl
  | succ r ih => rw [total, ih (fun t ht => h t (by omega)), h r (by omega)]; grind

private theorem total_congr {k : Nat} {f g : Nat → K}
    (h : ∀ t, t < k → f t = g t) : total k f = total k g := by
  induction k with
  | zero => rfl
  | succ r ih => rw [total, total, ih (fun t ht => h t (by omega)), h r (by omega)]

private theorem total_single (p : Nat) (hp : p < m) (x : K) :
    total m (fun a => if a = p then x else 0) = x := by
  have h : ∀ k, k ≤ m →
      total k (fun a => if a = p then x else 0) = if p < k then x else 0 := by
    intro k hk
    induction k with
    | zero => dsimp only [total]; rw [ite_eq_right (c := p < 0) (fun h => by omega)]
    | succ r ih =>
      rw [total, ih (by omega)]
      by_cases hrp : r = p
      · subst hrp
        rw [ite_eq_right (c := r < r) (fun h => by omega),
            ite_eq_left (c := r = r) rfl, ite_eq_left (c := r < r + 1) (by omega)]
        grind
      · rw [ite_eq_right (c := r = p) hrp]
        by_cases hlt : p < r
        · rw [ite_eq_left (c := p < r) hlt, ite_eq_left (c := p < r + 1) (by omega)]; grind
        · rw [ite_eq_right (c := p < r) hlt, ite_eq_right (c := p < r + 1) (fun h => by omega)]; grind
  rw [h m (Nat.le_refl m), ite_eq_left (c := p < m) hp]

private theorem total_double_single (p q : Nat) (hp : p < m) (hq : q < m) (x : K) :
    total m (fun a => total m (fun b => if a = p ∧ b = q then x else 0)) = x := by
  have hinner : ∀ a,
      total m (fun b => if a = p ∧ b = q then x else 0) = if a = p then x else 0 := by
    intro a
    by_cases hap : a = p
    · subst hap
      have hc : total m (fun b => if a = a ∧ b = q then x else 0) =
          total m (fun b => if b = q then x else 0) := by
        apply total_congr (k := m); intro b _
        by_cases hbq : b = q
        · rw [ite_eq_left (c := a = a ∧ b = q) ⟨rfl, hbq⟩, ite_eq_left (c := b = q) hbq]
        · rw [ite_eq_right (c := a = a ∧ b = q) (fun h => hbq h.2), ite_eq_right (c := b = q) hbq]
      rw [hc, total_single q hq x, ite_eq_left (c := a = a) rfl]
    · rw [ite_eq_right (c := a = p) hap]
      exact total_eq_zero (fun b _ => ite_eq_right (c := a = p ∧ b = q) (fun h => hap h.1))
  rw [total_congr (k := m) (fun a _ => hinner a), total_single p hp x]

private theorem skewUnit_entry (i j r c : Fin m) :
    (liftM K (skewUnit i j) r c : K) =
      (if r = i ∧ c = j then 1 else 0) - (if r = j ∧ c = i then 1 else 0) := by
  dsimp only [liftM, skewUnit, eUnit]
  by_cases h1 : r = i ∧ c = j
  · rw [ite_eq_left (c := r = i ∧ c = j) h1]
    by_cases h2 : r = j ∧ c = i
    · rw [ite_eq_left (c := r = j ∧ c = i) h2]; grind
    · rw [ite_eq_right (c := r = j ∧ c = i) h2]; grind
  · rw [ite_eq_right (c := r = i ∧ c = j) h1]
    by_cases h2 : r = j ∧ c = i
    · rw [ite_eq_left (c := r = j ∧ c = i) h2]; grind
    · rw [ite_eq_right (c := r = j ∧ c = i) h2]; grind

private theorem skew_term_entry (A : MatrixK K m) {a b : Nat} (ha : a < m) (hb : b < m)
    (hab : a < b) (r c : Fin m) :
    (mulP (A ⟨a, ha⟩ ⟨b, hb⟩) (liftM K (skewUnit ⟨a, ha⟩ ⟨b, hb⟩), fun _ _ => 0)).1 r c =
      if a = r.val ∧ b = c.val then A r c
      else if a = c.val ∧ b = r.val then -A c r
      else 0 := by
  dsimp only [mulP, scale]
  rw [skewUnit_entry]
  by_cases h1 : r = ⟨a, ha⟩ ∧ c = ⟨b, hb⟩
  · have hp : a = r.val ∧ b = c.val := ⟨(congrArg Fin.val h1.1).symm, (congrArg Fin.val h1.2).symm⟩
    have h2 : ¬ (r = ⟨b, hb⟩ ∧ c = ⟨a, ha⟩) := fun h => by
      have := congrArg Fin.val h1.1; have := congrArg Fin.val h.1; omega
    have er : (⟨a, ha⟩ : Fin m) = r := h1.1.symm
    have ec : (⟨b, hb⟩ : Fin m) = c := h1.2.symm
    rw [ite_eq_left (c := r = ⟨a, ha⟩ ∧ c = ⟨b, hb⟩) h1,
        ite_eq_right (c := r = ⟨b, hb⟩ ∧ c = ⟨a, ha⟩) h2,
        ite_eq_left (c := a = r.val ∧ b = c.val) hp, er, ec]
    grind
  · by_cases h2 : r = ⟨b, hb⟩ ∧ c = ⟨a, ha⟩
    · have hp1 : ¬ (a = r.val ∧ b = c.val) := fun h => h1 ⟨Fin.ext h.1.symm, Fin.ext h.2.symm⟩
      have hp2 : a = c.val ∧ b = r.val := ⟨(congrArg Fin.val h2.2).symm, (congrArg Fin.val h2.1).symm⟩
      have ec : (⟨a, ha⟩ : Fin m) = c := h2.2.symm
      have er : (⟨b, hb⟩ : Fin m) = r := h2.1.symm
      rw [ite_eq_right (c := r = ⟨a, ha⟩ ∧ c = ⟨b, hb⟩) h1,
          ite_eq_left (c := r = ⟨b, hb⟩ ∧ c = ⟨a, ha⟩) h2,
          ite_eq_right (c := a = r.val ∧ b = c.val) hp1,
          ite_eq_left (c := a = c.val ∧ b = r.val) hp2, ec, er]
      grind
    · have hp1 : ¬ (a = r.val ∧ b = c.val) := fun h => h1 ⟨Fin.ext h.1.symm, Fin.ext h.2.symm⟩
      have hp2 : ¬ (a = c.val ∧ b = r.val) := fun h => h2 ⟨Fin.ext h.2.symm, Fin.ext h.1.symm⟩
      rw [ite_eq_right (c := r = ⟨a, ha⟩ ∧ c = ⟨b, hb⟩) h1,
          ite_eq_right (c := r = ⟨b, hb⟩ ∧ c = ⟨a, ha⟩) h2,
          ite_eq_right (c := a = r.val ∧ b = c.val) hp1,
          ite_eq_right (c := a = c.val ∧ b = r.val) hp2]
      grind

private def skewTerm (A : MatrixK K m) (a b : Nat) : PairK K m :=
  if ha : a < m then
    if hb : b < m then
      if a < b then
        mulP (A ⟨a, ha⟩ ⟨b, hb⟩) (liftM K (skewUnit ⟨a, ha⟩ ⟨b, hb⟩), fun _ _ => 0)
      else (fun _ _ => 0, fun _ _ => 0)
    else (fun _ _ => 0, fun _ _ => 0)
  else (fun _ _ => 0, fun _ _ => 0)

private theorem skewTerm_mem_target (s : Bool) (A : MatrixK K m) (a b : Nat) :
    Target K m s (skewTerm A a b) := by
  dsimp only [skewTerm]
  by_cases ha : a < m
  · rw [dite_eq_left ha]
    by_cases hb : b < m
    · rw [dite_eq_left hb]
      by_cases hab : a < b
      · rw [if_pos hab]; exact Target.smul _ (skewUnit_mem_target_left s _ _)
      · rw [if_neg hab]; exact Target.zero (s := s)
    · rw [dite_eq_right hb]; exact Target.zero (s := s)
  · rw [dite_eq_right ha]; exact Target.zero (s := s)

private theorem skewTerm_entry1 (A : MatrixK K m) (a b : Nat) (r c : Fin m) :
    (skewTerm A a b).1 r c =
      if a < b then
        (if a = r.val ∧ b = c.val then A r c
         else if a = c.val ∧ b = r.val then -A c r
         else 0)
      else 0 := by
  dsimp only [skewTerm]
  by_cases ha : a < m
  · rw [dite_eq_left ha]
    by_cases hb : b < m
    · rw [dite_eq_left hb]
      by_cases hab : a < b
      · rw [if_pos hab, if_pos hab, skew_term_entry A ha hb hab]
      · rw [if_neg hab, if_neg hab]
    · rw [dite_eq_right hb]
      by_cases hab : a < b
      · rw [if_pos hab,
            ite_eq_right (c := a = r.val ∧ b = c.val) (fun h => hb (h.2 ▸ c.isLt)),
            ite_eq_right (c := a = c.val ∧ b = r.val) (fun h => hb (h.2 ▸ r.isLt))]
      · rw [if_neg hab]
  · rw [dite_eq_right ha]
    by_cases hab : a < b
    · rw [if_pos hab,
          ite_eq_right (c := a = r.val ∧ b = c.val) (fun h => ha (h.1 ▸ r.isLt)),
          ite_eq_right (c := a = c.val ∧ b = r.val) (fun h => ha (h.1 ▸ c.isLt))]
    · rw [if_neg hab]

private theorem skew_sum_upper (A : MatrixK K m) {r c : Fin m} (hrc : r.val < c.val) :
    total m (fun a => total m (fun b => (skewTerm A a b).1 r c)) = A r c := by
  have hs : ∀ a b, (skewTerm A a b).1 r c = if a = r.val ∧ b = c.val then A r c else 0 := by
    intro a b; rw [skewTerm_entry1]
    by_cases hab : a < b
    · rw [if_pos hab]
      by_cases hp : a = r.val ∧ b = c.val
      · rw [ite_eq_left (c := a = r.val ∧ b = c.val) hp,
            ite_eq_left (c := a = r.val ∧ b = c.val) hp]
      · have h2 : ¬ (a = c.val ∧ b = r.val) := fun ⟨h2a, h2b⟩ => by omega
        rw [ite_eq_right (c := a = r.val ∧ b = c.val) hp,
            ite_eq_right (c := a = c.val ∧ b = r.val) h2,
            ite_eq_right (c := a = r.val ∧ b = c.val) hp]
    · rw [if_neg hab,
          ite_eq_right (c := a = r.val ∧ b = c.val) (fun ⟨ha', hb'⟩ => hab (by omega))]
  rw [total_congr (k := m) (fun a _ => total_congr (k := m) (fun b _ => hs a b)),
      total_double_single r.val c.val r.isLt c.isLt (A r c)]

private theorem skew_sum_lower (A : MatrixK K m) (hA : isSkewK A) {r c : Fin m} (hcr : c.val < r.val) :
    total m (fun a => total m (fun b => (skewTerm A a b).1 r c)) = A r c := by
  have hs : ∀ a b, (skewTerm A a b).1 r c = if a = c.val ∧ b = r.val then A r c else 0 := by
    intro a b; rw [skewTerm_entry1]
    by_cases hab : a < b
    · rw [ite_eq_left hab]
      have h1 : ¬ (a = r.val ∧ b = c.val) := fun ⟨h1a, h1b⟩ => by omega
      rw [ite_eq_right (c := a = r.val ∧ b = c.val) h1]
      by_cases hp : a = c.val ∧ b = r.val
      · rw [ite_eq_left (c := a = c.val ∧ b = r.val) hp,
            ite_eq_left (c := a = c.val ∧ b = r.val) hp, hA r c]; grind
      · rw [ite_eq_right (c := a = c.val ∧ b = r.val) hp,
            ite_eq_right (c := a = c.val ∧ b = r.val) hp]
    · rw [ite_eq_right hab,
          ite_eq_right (c := a = c.val ∧ b = r.val) (fun ⟨ha', hb'⟩ => hab (by omega))]
  rw [total_congr (k := m) (fun a _ => total_congr (k := m) (fun b _ => hs a b)),
      total_double_single c.val r.val c.isLt r.isLt (A r c)]

private theorem skew_sum_diag (half : K) (hhalf : half * 2 = 1)
    (A : MatrixK K m) (hA : isSkewK A) (r : Fin m) :
    total m (fun a => total m (fun b => (skewTerm A a b).1 r r)) = A r r := by
  have hdiag : A r r = 0 := by
    have h1 := hA r r
    have h2 : A r r + A r r = 0 := by
      calc A r r + A r r = A r r + (-A r r) := by conv => lhs; rhs; rw [h1]
        _ = 0 := by grind
    calc A r r = 1 * A r r := by grind
      _ = (half * 2) * A r r := by rw [hhalf]
      _ = half * (A r r + A r r) := by grind
      _ = half * 0 := by rw [h2]
      _ = 0 := by grind
  have hs : ∀ a b, (skewTerm A a b).1 r r = 0 := by
    intro a b; rw [skewTerm_entry1]
    by_cases hab : a < b
    · rw [ite_eq_left hab]
      have h1 : ¬ (a = r.val ∧ b = r.val) := fun ⟨h1a, h1b⟩ => by omega
      rw [ite_eq_right (c := a = r.val ∧ b = r.val) h1,
          ite_eq_right (c := a = r.val ∧ b = r.val) h1]
    · rw [ite_eq_right hab]
  rw [total_congr (k := m) (fun a _ => total_eq_zero (fun b _ => hs a b)),
      total_eq_zero (fun _ _ => rfl), hdiag]

private theorem skew_left_mem_target (half : K) (hhalf : half * 2 = 1)
    (s : Bool) (A : MatrixK K m) (hA : isSkewK A) :
    Target K m s (A, fun _ _ => 0) := by
  have hmem := target_double_sum (k := m) (fun a b _ _ => skewTerm_mem_target s A a b)
  have h1 : (fun r c => total m (fun a => total m (fun b => (skewTerm A a b).1 r c))) = A := by
    funext r c
    by_cases hlt : r.val < c.val
    · exact skew_sum_upper A hlt
    · by_cases hgt : c.val < r.val
      · exact skew_sum_lower A hA hgt
      · have heq : r = c := Fin.ext (by omega); subst heq; exact skew_sum_diag half hhalf A hA r
  have h2 : (fun r c => total m (fun a => total m (fun b => (skewTerm A a b).2 r c))) =
      fun _ _ => (0 : K) := by
    funext r c
    have hz : ∀ a b, (skewTerm A a b).2 r c = 0 := by
      intro a b; dsimp only [skewTerm]
      by_cases ha : a < m
      · rw [dite_eq_left ha]
        by_cases hb : b < m
        · rw [dite_eq_left hb]
          by_cases hab : a < b
          · rw [ite_eq_left hab]; dsimp only [mulP, scale]; grind
          · rw [ite_eq_right hab]
        · rw [dite_eq_right hb]
      · rw [dite_eq_right ha]
    rw [total_congr (k := m) (fun a _ => total_eq_zero (fun b _ => hz a b)),
        total_eq_zero (fun _ _ => rfl)]
  rw [h1, h2] at hmem; exact hmem

private def swapPair (Z : PairK K m) : PairK K m := (Z.2, Z.1)

private theorem swapPair_mem_target_true {Z : PairK K m}
    (hz : Target K m true Z) : Target K m true (swapPair Z) := by
  induction hz with
  | zero =>
    dsimp only [swapPair]
    exact Target.zero
  | add _ _ u v =>
    dsimp only [swapPair, addP] at u v ⊢
    exact Target.add u v
  | smul c _ u =>
    dsimp only [swapPair, mulP] at u ⊢
    exact Target.smul c u
  | base U V h =>
    dsimp only [swapPair]
    change IsSkew U ∧ IsSkew V at h
    exact Target.base V U ⟨h.2, h.1⟩

private theorem skew_right_mem_target (half : K) (hhalf : half * 2 = 1)
    (B : MatrixK K m) (hB : isSkewK B) :
    Target K m true (fun _ _ => 0, B) :=
  swapPair_mem_target_true (skew_left_mem_target half hhalf true B hB)

private theorem symUnit_entry (i j r c : Fin m) :
    (liftM K (symUnit i j) r c : K) =
      (if r = i ∧ c = j then 1 else 0) + (if r = j ∧ c = i then 1 else 0) := by
  dsimp only [liftM, symUnit, eUnit]
  by_cases h1 : r = i ∧ c = j
  · rw [ite_eq_left (c := r = i ∧ c = j) h1]
    by_cases h2 : r = j ∧ c = i
    · rw [ite_eq_left (c := r = j ∧ c = i) h2]; grind
    · rw [ite_eq_right (c := r = j ∧ c = i) h2]; grind
  · rw [ite_eq_right (c := r = i ∧ c = j) h1]
    by_cases h2 : r = j ∧ c = i
    · rw [ite_eq_left (c := r = j ∧ c = i) h2]; grind
    · rw [ite_eq_right (c := r = j ∧ c = i) h2]; grind

private theorem sym_term_entry (B : MatrixK K m) {a b : Nat} (ha : a < m) (hb : b < m)
    (hab : a < b) (r c : Fin m) :
    (mulP (B ⟨a, ha⟩ ⟨b, hb⟩) (fun _ _ => 0, liftM K (symUnit ⟨a, ha⟩ ⟨b, hb⟩))).2 r c =
      if a = r.val ∧ b = c.val then B r c
      else if a = c.val ∧ b = r.val then B c r
      else 0 := by
  dsimp only [mulP, scale]
  rw [symUnit_entry]
  by_cases h1 : r = ⟨a, ha⟩ ∧ c = ⟨b, hb⟩
  · have hp : a = r.val ∧ b = c.val := ⟨(congrArg Fin.val h1.1).symm, (congrArg Fin.val h1.2).symm⟩
    have h2 : ¬ (r = ⟨b, hb⟩ ∧ c = ⟨a, ha⟩) := fun h => by
      have := congrArg Fin.val h1.1; have := congrArg Fin.val h.1; omega
    have er : (⟨a, ha⟩ : Fin m) = r := h1.1.symm
    have ec : (⟨b, hb⟩ : Fin m) = c := h1.2.symm
    rw [ite_eq_left (c := r = ⟨a, ha⟩ ∧ c = ⟨b, hb⟩) h1,
        ite_eq_right (c := r = ⟨b, hb⟩ ∧ c = ⟨a, ha⟩) h2,
        ite_eq_left (c := a = r.val ∧ b = c.val) hp, er, ec]
    grind
  · by_cases h2 : r = ⟨b, hb⟩ ∧ c = ⟨a, ha⟩
    · have hp1 : ¬ (a = r.val ∧ b = c.val) := fun h => h1 ⟨Fin.ext h.1.symm, Fin.ext h.2.symm⟩
      have hp2 : a = c.val ∧ b = r.val := ⟨(congrArg Fin.val h2.2).symm, (congrArg Fin.val h2.1).symm⟩
      have ec : (⟨a, ha⟩ : Fin m) = c := h2.2.symm
      have er : (⟨b, hb⟩ : Fin m) = r := h2.1.symm
      rw [ite_eq_right (c := r = ⟨a, ha⟩ ∧ c = ⟨b, hb⟩) h1,
          ite_eq_left (c := r = ⟨b, hb⟩ ∧ c = ⟨a, ha⟩) h2,
          ite_eq_right (c := a = r.val ∧ b = c.val) hp1,
          ite_eq_left (c := a = c.val ∧ b = r.val) hp2, ec, er]
      grind
    · have hp1 : ¬ (a = r.val ∧ b = c.val) := fun h => h1 ⟨Fin.ext h.1.symm, Fin.ext h.2.symm⟩
      have hp2 : ¬ (a = c.val ∧ b = r.val) := fun h => h2 ⟨Fin.ext h.2.symm, Fin.ext h.1.symm⟩
      rw [ite_eq_right (c := r = ⟨a, ha⟩ ∧ c = ⟨b, hb⟩) h1,
          ite_eq_right (c := r = ⟨b, hb⟩ ∧ c = ⟨a, ha⟩) h2,
          ite_eq_right (c := a = r.val ∧ b = c.val) hp1,
          ite_eq_right (c := a = c.val ∧ b = r.val) hp2]
      grind

-- Замена строк 707–730 в OddTargetCharacterization.lean:
private def symOffTerm (B : MatrixK K m) (a b : Nat) : PairK K m :=
  if ha : a < m then
    if hb : b < m then
      if a < b then
        mulP (B ⟨a, ha⟩ ⟨b, hb⟩) (fun _ _ => 0, liftM K (symUnit ⟨a, ha⟩ ⟨b, hb⟩))
      else (fun _ _ => 0, fun _ _ => 0)
    else (fun _ _ => 0, fun _ _ => 0)
  else (fun _ _ => 0, fun _ _ => 0)

private theorem symOffTerm_mem_target (B : MatrixK K m) (a b : Nat) :
    Target K m false (symOffTerm B a b) := by
  dsimp only [symOffTerm]
  by_cases ha : a < m
  · rw [dite_eq_left ha]
    by_cases hb : b < m
    · rw [dite_eq_left hb]
      by_cases hab : a < b
      · rw [ite_eq_left hab]
        have hne : (⟨a, ha⟩ : Fin m) ≠ ⟨b, hb⟩ :=
          fun h => Nat.ne_of_lt hab (congrArg Fin.val h)
        exact Target.smul _ (symUnit_mem_target_right hne)
      · rw [ite_eq_right hab]; exact Target.zero (s := false)
    · rw [dite_eq_right hb]; exact Target.zero (s := false)
  · rw [dite_eq_right ha]; exact Target.zero (s := false)

private theorem symOffTerm_entry1 (B : MatrixK K m) (a b : Nat) (r c : Fin m) :
    (symOffTerm B a b).1 r c = 0 := by
  dsimp only [symOffTerm]
  by_cases ha : a < m
  · rw [dite_eq_left ha]
    by_cases hb : b < m
    · rw [dite_eq_left hb]
      by_cases hab : a < b
      · rw [ite_eq_left hab]; dsimp only [mulP, scale]; grind
      · rw [ite_eq_right hab]
    · rw [dite_eq_right hb]
  · rw [dite_eq_right ha]

private theorem symOffTerm_entry2 (B : MatrixK K m) (a b : Nat) (r c : Fin m) :
    (symOffTerm B a b).2 r c =
      if a < b then
        (if a = r.val ∧ b = c.val then B r c
         else if a = c.val ∧ b = r.val then B c r
         else 0)
      else 0 := by
  dsimp only [symOffTerm]
  by_cases ha : a < m
  · rw [dite_eq_left ha]
    by_cases hb : b < m
    · rw [dite_eq_left hb]
      by_cases hab : a < b
      · rw [ite_eq_left hab]
        rw [ite_eq_left hab, sym_term_entry B ha hb hab]
      · rw [ite_eq_right hab]
        rw [ite_eq_right hab]
    · rw [dite_eq_right hb]
      by_cases hab : a < b
      · rw [ite_eq_left hab,
            ite_eq_right (c := a = r.val ∧ b = c.val) (fun h => hb (h.2 ▸ c.isLt)),
            ite_eq_right (c := a = c.val ∧ b = r.val) (fun h => hb (h.2 ▸ r.isLt))]
      · rw [ite_eq_right hab]
  · rw [dite_eq_right ha]
    by_cases hab : a < b
    · rw [ite_eq_left hab,
          ite_eq_right (c := a = r.val ∧ b = c.val) (fun h => ha (h.1 ▸ r.isLt)),
          ite_eq_right (c := a = c.val ∧ b = r.val) (fun h => ha (h.1 ▸ c.isLt))]
    · rw [ite_eq_right hab]

private def symOffMat (B : MatrixK K m) : MatrixK K m :=
  fun r c => if r = c then 0 else B r c

private theorem symOff_sum_upper (B : MatrixK K m) {r c : Fin m} (hrc : r.val < c.val) :
    total m (fun a => total m (fun b => (symOffTerm B a b).2 r c)) = B r c := by
  have hs : ∀ a b, (symOffTerm B a b).2 r c = if a = r.val ∧ b = c.val then B r c else 0 := by
    intro a b; rw [symOffTerm_entry2]
    by_cases hab : a < b
    · rw [ite_eq_left hab]
      by_cases hp : a = r.val ∧ b = c.val
      · rw [ite_eq_left (c := a = r.val ∧ b = c.val) hp,
            ite_eq_left (c := a = r.val ∧ b = c.val) hp]
      · have h2 : ¬ (a = c.val ∧ b = r.val) := fun ⟨h2a, h2b⟩ => by omega
        rw [ite_eq_right (c := a = r.val ∧ b = c.val) hp,
            ite_eq_right (c := a = c.val ∧ b = r.val) h2,
            ite_eq_right (c := a = r.val ∧ b = c.val) hp]
    · rw [ite_eq_right hab,
          ite_eq_right (c := a = r.val ∧ b = c.val) (fun ⟨ha', hb'⟩ => hab (by omega))]
  rw [total_congr (k := m) (fun a _ => total_congr (k := m) (fun b _ => hs a b)),
      total_double_single r.val c.val r.isLt c.isLt (B r c)]

private theorem symOff_sum_lower (B : MatrixK K m) (hB : isSymK B) {r c : Fin m} (hcr : c.val < r.val) :
    total m (fun a => total m (fun b => (symOffTerm B a b).2 r c)) = B r c := by
  have hs : ∀ a b, (symOffTerm B a b).2 r c = if a = c.val ∧ b = r.val then B r c else 0 := by
    intro a b; rw [symOffTerm_entry2]
    by_cases hab : a < b
    · rw [ite_eq_left hab]
      have h1 : ¬ (a = r.val ∧ b = c.val) := fun ⟨h1a, h1b⟩ => by omega
      rw [ite_eq_right (c := a = r.val ∧ b = c.val) h1]
      by_cases hp : a = c.val ∧ b = r.val
      · rw [ite_eq_left (c := a = c.val ∧ b = r.val) hp,
            ite_eq_left (c := a = c.val ∧ b = r.val) hp]
        exact hB r c
      · rw [ite_eq_right (c := a = c.val ∧ b = r.val) hp,
            ite_eq_right (c := a = c.val ∧ b = r.val) hp]
    · rw [ite_eq_right hab,
          ite_eq_right (c := a = c.val ∧ b = r.val) (fun ⟨ha', hb'⟩ => hab (by omega))]
  rw [total_congr (k := m) (fun a _ => total_congr (k := m) (fun b _ => hs a b)),
      total_double_single c.val r.val c.isLt r.isLt (B r c)]

private theorem symOff_sum_diag (B : MatrixK K m) (r : Fin m) :
    total m (fun a => total m (fun b => (symOffTerm B a b).2 r r)) = 0 := by
  have hz : ∀ a b, (symOffTerm B a b).2 r r = 0 := by
    intro a b; rw [symOffTerm_entry2]
    by_cases hab : a < b
    · rw [ite_eq_left hab,
          ite_eq_right (c := a = r.val ∧ b = r.val) (fun ⟨h1a, h1b⟩ => by omega),
          ite_eq_right (c := a = r.val ∧ b = r.val) (fun ⟨h1a, h1b⟩ => by omega)]
    · rw [ite_eq_right hab]
  rw [total_congr (k := m) (fun a _ => total_eq_zero (fun b _ => hz a b)),
      total_eq_zero (fun _ _ => rfl)]

private theorem symOff_mem_target (B : MatrixK K m) (hB : isSymK B) :
    Target K m false (fun _ _ => 0, symOffMat B) := by
  have hmem := target_double_sum (k := m) (fun a b _ _ => symOffTerm_mem_target B a b)
  have h1 : (fun r c => total m (fun a => total m (fun b => (symOffTerm B a b).1 r c))) =
      fun _ _ => (0 : K) := by
    funext r c
    rw [total_congr (k := m) (fun a _ => total_eq_zero (fun b _ => symOffTerm_entry1 B a b r c)),
        total_eq_zero (fun _ _ => rfl)]
  have h2 : (fun r c => total m (fun a => total m (fun b => (symOffTerm B a b).2 r c))) =
      symOffMat B := by
    funext r c; dsimp only [symOffMat]
    by_cases hrc : r = c
    · subst hrc; rw [ite_eq_left (c := r = r) rfl]; exact symOff_sum_diag B r
    · rw [ite_eq_right (c := r = c) hrc]
      have hne : r.val ≠ c.val := fun h => hrc (Fin.ext h)
      by_cases hlt : r.val < c.val
      · exact symOff_sum_upper B hlt
      · exact symOff_sum_lower B hB (by omega)
  rw [h1, h2] at hmem; exact hmem

private theorem diagDiff_entry (i0 i r c : Fin m) :
    (liftM K (diagDiff i0 i) r c : K) =
      (if r = i ∧ c = i then 1 else 0) - (if r = i0 ∧ c = i0 then 1 else 0) := by
  dsimp only [liftM, diagDiff, eUnit]
  by_cases h1 : r = i ∧ c = i
  · rw [ite_eq_left (c := r = i ∧ c = i) h1]
    by_cases h2 : r = i0 ∧ c = i0
    · rw [ite_eq_left (c := r = i0 ∧ c = i0) h2]; grind
    · rw [ite_eq_right (c := r = i0 ∧ c = i0) h2]; grind
  · rw [ite_eq_right (c := r = i ∧ c = i) h1]
    by_cases h2 : r = i0 ∧ c = i0
    · rw [ite_eq_left (c := r = i0 ∧ c = i0) h2]; grind
    · rw [ite_eq_right (c := r = i0 ∧ c = i0) h2]; grind

private def diagTerm (B : MatrixK K m) (hm : 0 < m) (a : Nat) : PairK K m :=
  if ha : a < m then
    mulP (B ⟨a, ha⟩ ⟨a, ha⟩) (fun _ _ => 0, liftM K (diagDiff ⟨0, hm⟩ ⟨a, ha⟩))
  else (fun _ _ => 0, fun _ _ => 0)

private theorem diagTerm_mem_target (B : MatrixK K m) (hm : 0 < m) (a : Nat) :
    Target K m false (diagTerm B hm a) := by
  dsimp only [diagTerm]
  by_cases ha : a < m
  · rw [dite_eq_left ha]
    exact Target.smul _ (diagDiff_mem_target_right ⟨0, hm⟩ ⟨a, ha⟩)
  · rw [dite_eq_right ha]; exact Target.zero (s := false)

private theorem diagTerm_entry1 (B : MatrixK K m) (hm : 0 < m) (a : Nat) (r c : Fin m) :
    (diagTerm B hm a).1 r c = 0 := by
  dsimp only [diagTerm]
  by_cases ha : a < m
  · rw [dite_eq_left ha]; dsimp only [mulP, scale]; grind
  · rw [dite_eq_right ha]

private theorem diagTerm_entry2 (B : MatrixK K m) (hm : 0 < m) (a : Nat) (r c : Fin m) :
    (diagTerm B hm a).2 r c =
      if ha : a < m then
        B ⟨a, ha⟩ ⟨a, ha⟩ *
          ((if r.val = a ∧ c.val = a then 1 else 0) -
           (if r.val = 0 ∧ c.val = 0 then 1 else 0))
      else 0 := by
  dsimp only [diagTerm]
  by_cases ha : a < m
  · rw [dite_eq_left ha, dite_eq_left ha]; dsimp only [mulP, scale]; rw [diagDiff_entry]
    have h1 : (r = ⟨a, ha⟩ ∧ c = ⟨a, ha⟩) = (r.val = a ∧ c.val = a) :=
      propext ⟨fun ⟨hr, hc⟩ => ⟨congrArg Fin.val hr, congrArg Fin.val hc⟩,
               fun ⟨hr, hc⟩ => ⟨Fin.ext hr, Fin.ext hc⟩⟩
    have h0 : (r = ⟨0, hm⟩ ∧ c = ⟨0, hm⟩) = (r.val = 0 ∧ c.val = 0) :=
      propext ⟨fun ⟨hr, hc⟩ => ⟨congrArg Fin.val hr, congrArg Fin.val hc⟩,
               fun ⟨hr, hc⟩ => ⟨Fin.ext hr, Fin.ext hc⟩⟩
    simp only [h1, h0]
  · rw [dite_eq_right ha, dite_eq_right ha]

private def diagMat (B : MatrixK K m) : MatrixK K m :=
  fun r c => if r = c then B r r else 0

private theorem diag_sum_zero (B : MatrixK K m) (hm : 0 < m) (htr : traceK B = 0) :
    total m (fun a => (diagTerm B hm a).2 ⟨0, hm⟩ ⟨0, hm⟩) = B ⟨0, hm⟩ ⟨0, hm⟩ := by
  have hs : ∀ a, (diagTerm B hm a).2 ⟨0, hm⟩ ⟨0, hm⟩ =
      (if a = 0 then B ⟨0, hm⟩ ⟨0, hm⟩ else 0) -
      (if ha : a < m then B ⟨a, ha⟩ ⟨a, ha⟩ else 0) := by
    intro a; rw [diagTerm_entry2]; dsimp only
    by_cases ha : a < m
    · rw [dite_eq_left ha, dite_eq_left ha]
      by_cases ha0 : a = 0
      · subst ha0
        simp only [and_self, ite_true]; grind
      · rw [ite_eq_right (c := (0 : Nat) = a ∧ (0 : Nat) = a) (fun ⟨h, _⟩ => ha0 h.symm),
            ite_eq_left (c := (0 : Nat) = 0 ∧ (0 : Nat) = 0) ⟨rfl, rfl⟩,
            ite_eq_right (c := a = 0) ha0]; grind
    · rw [dite_eq_right ha, dite_eq_right ha,
          ite_eq_right (c := a = 0) (fun h => ha (h ▸ hm))]; grind
  have hsub : ∀ k,
      total k (fun a => (if a = 0 then B ⟨0, hm⟩ ⟨0, hm⟩ else 0) -
                       (if ha : a < m then B ⟨a, ha⟩ ⟨a, ha⟩ else 0)) =
      total k (fun a => if a = 0 then B ⟨0, hm⟩ ⟨0, hm⟩ else 0) -
      total k (fun a => if ha : a < m then B ⟨a, ha⟩ ⟨a, ha⟩ else 0) := by
    intro k
    induction k with
    | zero => dsimp only [total]; grind
    | succ t ih => dsimp only [total]; rw [ih]; grind
  rw [total_congr (k := m) (fun a _ => hs a), hsub m, total_single 0 hm (B ⟨0, hm⟩ ⟨0, hm⟩)]
  change B ⟨0, hm⟩ ⟨0, hm⟩ - traceK B = B ⟨0, hm⟩ ⟨0, hm⟩
  rw [htr]; grind

private theorem diag_sum_pos (B : MatrixK K m) (hm : 0 < m) {r : Fin m} (hr0 : r.val ≠ 0) :
    total m (fun a => (diagTerm B hm a).2 r r) = B r r := by
  have hs : ∀ a, (diagTerm B hm a).2 r r = if a = r.val then B r r else 0 := by
    intro a; rw [diagTerm_entry2]
    by_cases ha : a < m
    · rw [dite_eq_left ha]
      rw [ite_eq_right (c := r.val = 0 ∧ r.val = 0) (fun ⟨h, _⟩ => hr0 h)]
      by_cases har : a = r.val
      · subst har
        simp only [and_self, ite_true]; grind
      · rw [ite_eq_right (c := r.val = a ∧ r.val = a) (fun ⟨h, _⟩ => har h.symm),
            ite_eq_right (c := a = r.val) har]; grind
    · rw [dite_eq_right ha,
          ite_eq_right (c := a = r.val) (fun h => ha (h ▸ r.isLt))]
  rw [total_congr (k := m) (fun a _ => hs a), total_single r.val r.isLt (B r r)]

private theorem diagMat_mem_target (B : MatrixK K m) (htr : traceK B = 0) :
    Target K m false (fun _ _ => 0, diagMat B) := by
  by_cases hm : 0 < m
  · have hmem := target_sum (k := m) (fun a _ => diagTerm_mem_target B hm a)
    have h1 : (fun r c => total m (fun a => (diagTerm B hm a).1 r c)) = fun _ _ => (0 : K) := by
      funext r c; exact total_eq_zero (fun a _ => diagTerm_entry1 B hm a r c)
    have h2 : (fun r c => total m (fun a => (diagTerm B hm a).2 r c)) = diagMat B := by
      funext r c; dsimp only [diagMat]
      by_cases hrc : r = c
      · subst hrc; rw [ite_eq_left (c := r = r) rfl]
        by_cases hr0 : r.val = 0
        · have heq : r = ⟨0, hm⟩ := Fin.ext hr0; subst heq; exact diag_sum_zero B hm htr
        · exact diag_sum_pos B hm hr0
      · rw [ite_eq_right (c := r = c) hrc]
        have hz : ∀ a, (diagTerm B hm a).2 r c = 0 := by
          intro a; rw [diagTerm_entry2]
          by_cases ha : a < m
          · rw [dite_eq_left ha,
                ite_eq_right (c := r.val = a ∧ c.val = a) (fun ⟨hr, hc⟩ => hrc (Fin.ext (hr.trans hc.symm))),
                ite_eq_right (c := r.val = 0 ∧ c.val = 0) (fun ⟨hr, hc⟩ => hrc (Fin.ext (hr.trans hc.symm)))]; grind
          · rw [dite_eq_right ha]
        exact total_eq_zero (fun a _ => hz a)
    rw [h1, h2] at hmem; exact hmem
  · have hm0 : m = 0 := by omega
    subst hm0
    have hz : (fun _ _ : Fin 0 => (0 : K)) = diagMat B := by
      funext r; exact Fin.elim0 r
    rw [← hz]; exact Target.zero (s := false)

private theorem sym_traceless_right_mem_target (B : MatrixK K m)
    (hB : isSymK B) (htr : traceK B = 0) :
    Target K m false (fun _ _ => 0, B) := by
  have hsum : addP (fun _ _ => 0, symOffMat B) (fun _ _ => 0, diagMat B) =
      (fun _ _ => 0, B) := by
    apply Prod.ext
    · funext r c; dsimp only [addP, plus]; grind
    · funext r c; dsimp only [addP, plus, symOffMat, diagMat]
      by_cases hrc : r = c
      · rw [ite_eq_left (c := r = c) hrc]; subst hrc; grind
      · rw [ite_eq_right (c := r = c) hrc]; grind
  rw [← hsum]
  exact Target.add (symOff_mem_target B hB) (diagMat_mem_target B htr)

theorem cond_to_target (half : K) (hhalf : half * 2 = 1)
    {s : Bool} {Z : PairK K m} (hc : targetCond s Z) :
    Target K m s Z := by
  have hsplit : addP (Z.1, fun _ _ => 0) (fun _ _ => 0, Z.2) = Z := by
    apply Prod.ext
    · funext r c; dsimp only [addP, plus]; grind
    · funext r c; dsimp only [addP, plus]; grind
  rw [← hsplit]
  cases s
  · dsimp only [targetCond] at hc
    exact Target.add (skew_left_mem_target half hhalf false Z.1 hc.1)
      (sym_traceless_right_mem_target Z.2 hc.2.1 hc.2.2)
  · dsimp only [targetCond] at hc
    exact Target.add (skew_left_mem_target half hhalf true Z.1 hc.1)
      (skew_right_mem_target half hhalf Z.2 hc.2)

theorem target_iff_cond (half : K) (hhalf : half * 2 = 1)
    (s : Bool) (Z : PairK K m) :
    Target K m s Z ↔ targetCond s Z :=
  ⟨target_to_cond, cond_to_target half hhalf⟩

end OddScalar

#print axioms OddScalar.target_iff_cond

