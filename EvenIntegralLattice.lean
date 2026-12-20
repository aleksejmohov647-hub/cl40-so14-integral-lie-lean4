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
  by_cases h1 : c = u ∧ r = v <;> by_cases h2 : c = v ∧ r = u <;>
    by_cases h3 : r = u ∧ c = v <;> by_cases h4 : r = v ∧ c = u <;>
    simp_all

theorem elemF_self {N : Nat} (u r c : Fin N) : elemF u u r c = 0 := by
  dsimp only [elemF]
  omega

end EvenIntegralLattice
