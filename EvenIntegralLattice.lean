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
        rw [sumFin_zero k f (fun i hi => hzero i (by omega) (by omega))]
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
end EvenIntegralLattice
