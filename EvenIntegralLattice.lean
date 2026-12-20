namespace EvenIntegralLattice

abbrev IMat (N : Nat) := Fin N → Fin N → Int

def sumFin : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumFin k f + f k

def matZero (N : Nat) : IMat N := fun _ _ => 0

def matAdd {N : Nat} (A B : IMat N) : IMat N :=
  fun r c => A r c + B r c

def matSub {N : Nat} (A B : IMat N) : IMat N :=
  fun r c => A r c - B r c

def matScale {N : Nat} (k : Int) (A : IMat N) : IMat N :=
  fun r c => k * A r c

def matMul {N : Nat} (A B : IMat N) : IMat N :=
  fun r c => sumFin N (fun k => if hk : k < N then A r ⟨k, hk⟩ * B ⟨k, hk⟩ c else 0)

def matComm {N : Nat} (A B : IMat N) : IMat N :=
  matSub (matMul A B) (matMul B A)

/-- Целочисленная кососимметричная матрица из `S_n`. -/
def IsSkew {N : Nat} (A : IMat N) : Prop :=
  ∀ r c : Fin N, A c r = -A r c

/-- Элементарное вращение `F(u, v) = e_u e_v^T - e_v e_u^T`. -/
def elemF {N : Nat} (u v : Fin N) : IMat N :=
  fun r c => (if r = u ∧ c = v then 1 else 0) - (if r = v ∧ c = u then 1 else 0)

/-- Целочисленное замыкание Ли `L`, порождённое `gen` (без деления на `2`). -/
inductive InLieSpan {N : Nat} (gen : IMat N → Prop) : IMat N → Prop where
  | ofGen {A : IMat N} : gen A → InLieSpan gen A
  | zero : InLieSpan gen (matZero N)
  | add {A B : IMat N} : InLieSpan gen A → InLieSpan gen B → InLieSpan gen (matAdd A B)
  | sub {A B : IMat N} : InLieSpan gen A → InLieSpan gen B → InLieSpan gen (matSub A B)
  | smul (k : Int) {A : IMat N} : InLieSpan gen A → InLieSpan gen (matScale k A)
  | comm {A B : IMat N} : InLieSpan gen A → InLieSpan gen B → InLieSpan gen (matComm A B)

theorem elemF_isSkew {N : Nat} (u v : Fin N) : IsSkew (elemF u v) := by
  intro r c
  dsimp only [elemF]
  have h1 : (c = u ∧ r = v) ↔ (r = v ∧ c = u) := and_comm
  have h2 : (c = v ∧ r = u) ↔ (r = u ∧ c = v) := and_comm
  simp only [h1, h2]
  omega

theorem elemF_self {N : Nat} (u r c : Fin N) : elemF u u r c = 0 := by
  dsimp only [elemF]
  omega

theorem sumFin_congr :
    ∀ (k : Nat) (f g : Nat → Int),
      (∀ i, i < k → f i = g i) → sumFin k f = sumFin k g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
      dsimp only [sumFin]
      rw [sumFin_congr k f g (fun i hi => h i (by omega)), h k (by omega)]

theorem isSkew_diag_zero {N : Nat} {A : IMat N} (hA : IsSkew A) (r : Fin N) :
    A r r = 0 := by
  have h := hA r r
  omega

theorem matMul_transpose_of_isSkew {N : Nat} {A B : IMat N}
    (hA : IsSkew A) (hB : IsSkew B) (r c : Fin N) :
    matMul A B c r = matMul B A r c := by
  unfold matMul
  apply sumFin_congr
  intro k hk
  rw [dite_eq_left hk, dite_eq_left hk]
  rw [hA ⟨k, hk⟩ c, hB r ⟨k, hk⟩, Int.neg_mul_neg, Int.mul_comm]

theorem matComm_isSkew {N : Nat} {A B : IMat N}
    (hA : IsSkew A) (hB : IsSkew B) : IsSkew (matComm A B) := by
  intro r c
  dsimp only [matComm, matSub]
  rw [matMul_transpose_of_isSkew hA hB r c, matMul_transpose_of_isSkew hB hA r c]
  omega

/-- Правое включение `L ⊆ S_n`: если генераторы кососимметричны, то всё `InLieSpan gen` лежит в `S_n`. -/
theorem inLieSpan_isSkew {N : Nat} {gen : IMat N → Prop}
    (hgen : ∀ A, gen A → IsSkew A) {A : IMat N} (hA : InLieSpan gen A) : IsSkew A := by
  induction hA with
  | ofGen h => exact hgen _ h
  | zero => intro r c; dsimp only [matZero]; omega
  | add _ _ ih1 ih2 =>
      intro r c; dsimp only [matAdd]; rw [ih1 r c, ih2 r c]; omega
  | sub _ _ ih1 ih2 =>
      intro r c; dsimp only [matSub]; rw [ih1 r c, ih2 r c]; omega
  | smul k _ ih =>
      intro r c; dsimp only [matScale]; rw [ih r c, Int.mul_neg]
  | comm _ _ ih1 ih2 => exact matComm_isSkew ih1 ih2

#print axioms inLieSpan_isSkew

-- EvenIntegralLattice.lean | строки 99–217: sumFin_zero .. end EvenIntegralLattice
theorem sumFin_zero : ∀ (k : Nat) (f : Nat → Int),
    (∀ i, i < k → f i = 0) → sumFin k f = 0
  | 0, _, _ => rfl
  | k + 1, f, h => by
      dsimp only [sumFin]
      rw [sumFin_zero k f (fun i hi => h i (by omega)), h k (by omega)]
      omega

theorem sumFin_single : ∀ (k idx : Nat) (f : Nat → Int),
    idx < k → (∀ i, i < k → i ≠ idx → f i = 0) → sumFin k f = f idx
  | 0, _, _, hidx, _ => by omega
  | k + 1, idx, f, hidx, hzero => by
      dsimp only [sumFin]
      by_cases h : idx = k
      · subst h
        rw [sumFin_zero idx f (fun i hi => hzero i (by omega) (by omega))]
        omega
      · have hlt : idx < k := by omega
        rw [sumFin_single k idx f hlt (fun i hi hne => hzero i (by omega) hne),
            hzero k (by omega) (Ne.symm h)]
        omega

theorem elemF_mul_adj {N : Nat} (a b c : Fin N)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (r s : Fin N) :
    matMul (elemF a b) (elemF b c) r s = if r = a ∧ s = c then 1 else 0 := by
  unfold matMul
  have hsingle :
      sumFin N (fun k => if hk : k < N then elemF a b r ⟨k, hk⟩ * elemF b c ⟨k, hk⟩ s else 0) =
      (if hk : b.val < N then elemF a b r ⟨b.val, hk⟩ * elemF b c ⟨b.val, hk⟩ s else 0) := by
    apply sumFin_single N b.val _ b.isLt
    intro k hk hne
    rw [dite_eq_left hk]
    have hkb : (⟨k, hk⟩ : Fin N) ≠ b := fun heq => hne (congrArg Fin.val heq)
    by_cases hka : (⟨k, hk⟩ : Fin N) = a
    · have hz2 : elemF b c ⟨k, hk⟩ s = 0 := by
        rw [hka]; dsimp only [elemF]; simp [hab, hac]
      rw [hz2, Int.mul_zero]
    · have hz1 : elemF a b r ⟨k, hk⟩ = 0 := by
        dsimp only [elemF]; simp [hka, hkb]
      rw [hz1, Int.zero_mul]
  rw [hsingle, dite_eq_left b.isLt]
  have hbf : (⟨b.val, b.isLt⟩ : Fin N) = b := Fin.ext rfl
  rw [hbf]; dsimp only [elemF]
  by_cases hra : r = a <;> by_cases hsc : s = c <;>
    simp [hra, hsc, hbc, Ne.symm hab, Ne.symm hbc]

theorem elemF_comm_adj {N : Nat} (a b c : Fin N)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    matComm (elemF a b) (elemF b c) = elemF a c := by
  funext r s
  dsimp only [matComm, matSub]
  rw [elemF_mul_adj a b c hab hbc hac r s]
  have h1 := (matMul_transpose_of_isSkew (elemF_isSkew a b) (elemF_isSkew b c) r s).symm
  rw [h1, elemF_mul_adj a b c hab hbc hac s r]
  have heq : (s = a ∧ r = c) ↔ (r = c ∧ s = a) := and_comm
  simp only [heq]
  rfl

#print axioms elemF_comm_adj
-- EvenIntegralLattice.lean | строка 157: sumFin_mul_left .. end EvenIntegralLattice
theorem sumFin_mul_left (k : Int) : ∀ (n : Nat) (f : Nat → Int),
    sumFin n (fun i => k * f i) = k * sumFin n f
  | 0, _ => by dsimp only [sumFin]; omega
  | n + 1, f => by
      dsimp only [sumFin]
      rw [sumFin_mul_left k n f, ← Int.mul_add]

theorem matMul_smul_left {N : Nat} (k : Int) (A B : IMat N) (r s : Fin N) :
    matMul (matScale k A) B r s = k * matMul A B r s := by
  unfold matMul matScale
  rw [← sumFin_mul_left k N]
  apply sumFin_congr
  intro i hi
  rw [dite_eq_left hi, dite_eq_left hi, Int.mul_assoc]

theorem matMul_smul_right {N : Nat} (k : Int) (A B : IMat N) (r s : Fin N) :
    matMul A (matScale k B) r s = k * matMul A B r s := by
  unfold matMul matScale
  rw [← sumFin_mul_left k N]
  apply sumFin_congr
  intro i hi
  rw [dite_eq_left hi, dite_eq_left hi]
  rw [← Int.mul_assoc, Int.mul_comm (A r ⟨i, hi⟩) k, Int.mul_assoc]

theorem matComm_smul_left {N : Nat} (k : Int) (A B : IMat N) :
    matComm (matScale k A) B = matScale k (matComm A B) := by
  funext r s
  dsimp only [matComm, matSub, matScale]
  rw [matMul_smul_left, matMul_smul_right, ← Int.mul_sub]

theorem inLieSpan_smul_chain {N : Nat} {gen : IMat N → Prop} (k : Int)
    (a b c : Fin N) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : InLieSpan gen (matScale k (elemF a b)))
    (h2 : InLieSpan gen (elemF b c)) :
    InLieSpan gen (matScale k (elemF a c)) := by
  have hc : matComm (matScale k (elemF a b)) (elemF b c) = matScale k (elemF a c) := by
    rw [matComm_smul_left, elemF_comm_adj a b c hab hbc hac]
  rw [← hc]
  exact InLieSpan.comm h1 h2

theorem inLieSpan_four_chain {N : Nat} {gen : IMat N → Prop}
    (a b c : Fin N) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : InLieSpan gen (matScale 4 (elemF a b)))
    (h2 : InLieSpan gen (elemF b c)) :
    InLieSpan gen (matScale 4 (elemF a c)) :=
  inLieSpan_smul_chain 4 a b c hab hbc hac h1 h2

#print axioms inLieSpan_four_chain
-- EvenIntegralLattice.lean | строка 211: sumMat .. end EvenIntegralLattice
def sumMat {N : Nat} : Nat → (Nat → IMat N) → IMat N
  | 0, _ => matZero N
  | k + 1, F => matAdd (sumMat k F) (F k)

theorem sumMat_apply {N : Nat} : ∀ (k : Nat) (F : Nat → IMat N) (r c : Fin N),
    sumMat k F r c = sumFin k (fun i => F i r c)
  | 0, _, _, _ => rfl
  | k + 1, F, r, c => by
      dsimp only [sumMat, matAdd, sumFin]
      rw [sumMat_apply k F r c]

theorem inLieSpan_sumMat {N : Nat} {gen : IMat N → Prop} :
    ∀ (k : Nat) (F : Nat → IMat N),
      (∀ i, i < k → InLieSpan gen (F i)) → InLieSpan gen (sumMat k F)
  | 0, _, _ => InLieSpan.zero
  | k + 1, F, h =>
      InLieSpan.add
        (inLieSpan_sumMat k F (fun i hi => h i (by omega)))
        (h k (by omega))

def upperPairTerm {N : Nat} (A : IMat N) (u v : Nat) : IMat N :=
  if hu : u < N then
    if hv : v < N then
      if u < v then matScale (A ⟨u, hu⟩ ⟨v, hv⟩) (elemF ⟨u, hu⟩ ⟨v, hv⟩)
      else matZero N
    else matZero N
  else matZero N

theorem four_skew_in_lieSpan {N : Nat} {gen : IMat N → Prop}
    (h4 : ∀ u v : Fin N, u.val < v.val → InLieSpan gen (matScale 4 (elemF u v)))
    (A : IMat N) :
    InLieSpan gen (sumMat N (fun u => sumMat N (fun v => matScale 4 (upperPairTerm A u v)))) := by
  have hz : matScale 4 (matZero N) = matZero N := by
    funext r c; dsimp only [matScale, matZero]; omega
  apply inLieSpan_sumMat
  intro u hu
  apply inLieSpan_sumMat
  intro v hv
  dsimp only [upperPairTerm]
  rw [dite_eq_left hu, dite_eq_left hv]
  by_cases huv : u < v
  · rw [ite_eq_left huv]
    have hcomm :
        matScale 4 (matScale (A ⟨u, hu⟩ ⟨v, hv⟩) (elemF ⟨u, hu⟩ ⟨v, hv⟩)) =
        matScale (A ⟨u, hu⟩ ⟨v, hv⟩) (matScale 4 (elemF ⟨u, hu⟩ ⟨v, hv⟩)) := by
      funext r c; dsimp only [matScale]
      rw [← Int.mul_assoc, Int.mul_comm 4 _, Int.mul_assoc]
    rw [hcomm]
    exact InLieSpan.smul _ (h4 ⟨u, hu⟩ ⟨v, hv⟩ huv)
  · rw [ite_eq_right huv, hz]
    exact InLieSpan.zero

#print axioms four_skew_in_lieSpan
-- EvenIntegralLattice.lean | Блок 1: upperPairTerm_eq_zero .. end EvenIntegralLattice
theorem upperPairTerm_eq_zero {N : Nat} (A : IMat N) (r c : Fin N)
    {u v : Nat} (hu : u < N) (hv : v < N)
    (h1 : u < v → ¬(u = r.val ∧ v = c.val))
    (h2 : u < v → ¬(u = c.val ∧ v = r.val)) :
    upperPairTerm A u v r c = 0 := by
  dsimp only [upperPairTerm]
  rw [dite_eq_left hu, dite_eq_left hv]
  by_cases huv : u < v
  · rw [ite_eq_left huv]; dsimp only [matScale, elemF]
    have n1 : ¬(r = ⟨u, hu⟩ ∧ c = ⟨v, hv⟩) := fun ⟨er, ec⟩ =>
      h1 huv ⟨(congrArg Fin.val er).symm, (congrArg Fin.val ec).symm⟩
    have n2 : ¬(r = ⟨v, hv⟩ ∧ c = ⟨u, hu⟩) := fun ⟨er, ec⟩ =>
      h2 huv ⟨(congrArg Fin.val ec).symm, (congrArg Fin.val er).symm⟩
    rw [ite_eq_right n1, ite_eq_right n2]; omega
  · rw [ite_eq_right huv]; rfl

theorem upperPairTerm_self_lt {N : Nat} (A : IMat N) {r c : Fin N}
    (hrc : r.val < c.val) :
    upperPairTerm A r.val c.val r c = A r c := by
  dsimp only [upperPairTerm]
  rw [dite_eq_left r.isLt, dite_eq_left c.isLt, ite_eq_left hrc]
  dsimp only [matScale, elemF]
  have p1 : r = ⟨r.val, r.isLt⟩ ∧ c = ⟨c.val, c.isLt⟩ := ⟨Fin.ext rfl, Fin.ext rfl⟩
  have n2 : ¬(r = ⟨c.val, c.isLt⟩ ∧ c = ⟨r.val, r.isLt⟩) := fun ⟨er, _⟩ => by
    have hval : r.val = c.val := congrArg Fin.val er
    omega
  rw [ite_eq_left p1, ite_eq_right n2]
  have hr : (⟨r.val, r.isLt⟩ : Fin N) = r := Fin.ext rfl
  have hc : (⟨c.val, c.isLt⟩ : Fin N) = c := Fin.ext rfl
  rw [hr, hc]; omega

theorem upperPairTerm_self_gt {N : Nat} {A : IMat N} (hA : IsSkew A) {r c : Fin N}
    (hcr : c.val < r.val) :
    upperPairTerm A c.val r.val r c = A r c := by
  dsimp only [upperPairTerm]
  rw [dite_eq_left c.isLt, dite_eq_left r.isLt, ite_eq_left hcr]
  dsimp only [matScale, elemF]
  have n1 : ¬(r = ⟨c.val, c.isLt⟩ ∧ c = ⟨r.val, r.isLt⟩) := fun ⟨er, _⟩ => by
    have hval : r.val = c.val := congrArg Fin.val er
    omega
  have p2 : r = ⟨r.val, r.isLt⟩ ∧ c = ⟨c.val, c.isLt⟩ := ⟨Fin.ext rfl, Fin.ext rfl⟩
  rw [ite_eq_right n1, ite_eq_left p2]
  have hr : (⟨r.val, r.isLt⟩ : Fin N) = r := Fin.ext rfl
  have hc : (⟨c.val, c.isLt⟩ : Fin N) = c := Fin.ext rfl
  rw [hr, hc, hA c r]; omega

-- EvenIntegralLattice.lean | Блок 2: skew_eq_sum_upperPair .. end EvenIntegralLattice
theorem skew_eq_sum_upperPair {N : Nat} {A : IMat N} (hA : IsSkew A) :
    A = sumMat N (fun u => sumMat N (fun v => upperPairTerm A u v)) := by
  funext r c
  rw [sumMat_apply]
  have hrow : ∀ u, u < N →
      sumMat N (fun v => upperPairTerm A u v) r c =
      sumFin N (fun v => upperPairTerm A u v r c) := fun u _ => sumMat_apply N _ r c
  rw [sumFin_congr N _ _ hrow]
  by_cases hrc : r.val < c.val
  · rw [sumFin_single N r.val _ r.isLt]
    · rw [sumFin_single N c.val _ c.isLt]
      · exact (upperPairTerm_self_lt A hrc).symm
      · intro v hv hvc
        exact upperPairTerm_eq_zero A r c r.isLt hv
          (fun _ ⟨_, h⟩ => hvc h) (fun huv ⟨h, _⟩ => by omega)
    · intro u hu hur
      apply sumFin_zero N; intro v hv
      exact upperPairTerm_eq_zero A r c hu hv
        (fun _ ⟨h, _⟩ => hur h) (fun huv ⟨h1, h2⟩ => by omega)
  · by_cases hcr : c.val < r.val
    · rw [sumFin_single N c.val _ c.isLt]
      · rw [sumFin_single N r.val _ r.isLt]
        · exact (upperPairTerm_self_gt hA hcr).symm
        · intro v hv hvr
          exact upperPairTerm_eq_zero A r c c.isLt hv
            (fun huv ⟨h, _⟩ => by omega) (fun _ ⟨_, h⟩ => hvr h)
      · intro u hu huc
        apply sumFin_zero N; intro v hv
        exact upperPairTerm_eq_zero A r c hu hv
          (fun huv ⟨h1, h2⟩ => by omega) (fun _ ⟨h, _⟩ => huc h)
    · have heq : r = c := Fin.ext (by omega)
      subst heq
      rw [isSkew_diag_zero hA r]
      symm; apply sumFin_zero N; intro u hu
      apply sumFin_zero N; intro v hv
      exact upperPairTerm_eq_zero A r r hu hv
        (fun huv ⟨h1, h2⟩ => by omega) (fun huv ⟨h1, h2⟩ => by omega)

-- EvenIntegralLattice.lean | Блок 2 (фикс строки 362): sandwich_four_skew .. end EvenIntegralLattice
theorem sandwich_four_skew {N : Nat} {gen : IMat N → Prop}
    (hgen : ∀ B, gen B → IsSkew B)
    (h4 : ∀ u v : Fin N, u.val < v.val → InLieSpan gen (matScale 4 (elemF u v))) :
    (∀ A : IMat N, IsSkew A → InLieSpan gen (matScale 4 A)) ∧
    (∀ B : IMat N, InLieSpan gen B → IsSkew B) := by
  refine ⟨?_, fun _ hB => inLieSpan_isSkew hgen hB⟩
  intro A hA
  have hEq : matScale 4 A =
      sumMat N (fun u => sumMat N (fun v => matScale 4 (upperPairTerm A u v))) := by
    funext r c
    dsimp only [matScale]
    have hA' := congrFun (congrFun (skew_eq_sum_upperPair hA) r) c
    rw [hA', sumMat_apply, ← sumFin_mul_left 4 N, sumMat_apply]
    apply sumFin_congr; intro u _
    rw [sumMat_apply, ← sumFin_mul_left 4 N, sumMat_apply]
    dsimp only [matScale]
    rfl
  rw [hEq]
  exact four_skew_in_lieSpan h4 A

#print axioms sandwich_four_skew
end EvenIntegralLattice
