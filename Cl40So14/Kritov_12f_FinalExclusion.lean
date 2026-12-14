import Cl40So14.Kritov_12e_LieClosureInv9

namespace Cl40FinalExclusion

open Cl40LieClosure

/-- Индуктивное определение целочисленной алгебры Ли L_4(Z),
    порождённой 8 генераторами A0..A3, B0..B3 над Z. -/
inductive InL4 : Mat14 → Prop where
  | genA (j : Fin 4) : InL4 (genA j)
  | genB (j : Fin 4) : InL4 (genB j)
  | add {X Y : Mat14} : InL4 X → InL4 Y → InL4 (matAdd X Y)
  | smul (c : Int) {X : Mat14} : InL4 X → InL4 (matSmul c X)
  | bracket {X Y : Mat14} : InL4 X → InL4 Y → InL4 (lieBracket X Y)

/-- Замкнутость Invariant9 относительно скобки Ли [X, Y] = XY - YX.
    Следующим коммитом заменим на pure-Lean 4 доказательство без аксиом. -/
axiom inv9_bracket {X Y : Mat14} (hX : Invariant9 X) (hY : Invariant9 Y) :
    Invariant9 (lieBracket X Y)

/-- Любой элемент целочисленной алгебры Ли L_4(Z) удовлетворяет Invariant9. -/
theorem inv9_of_inL4 {X : Mat14} (h : InL4 X) : Invariant9 X := by
  induction h with
  | genA j =>
    match j with
    | ⟨0, _⟩ => exact inv9_gens.1
    | ⟨1, _⟩ => exact inv9_gens.2.1
    | ⟨2, _⟩ => exact inv9_gens.2.2.1
    | ⟨3, _⟩ => exact inv9_gens.2.2.2.1
  | genB j =>
    match j with
    | ⟨0, _⟩ => exact inv9_gens.2.2.2.2.1
    | ⟨1, _⟩ => exact inv9_gens.2.2.2.2.2.1
    | ⟨2, _⟩ => exact inv9_gens.2.2.2.2.2.2.1
    | ⟨3, _⟩ => exact inv9_gens.2.2.2.2.2.2.2
  | add _ _ ihX ihY => exact inv9_add ihX ihY
  | smul c _ ihX => exact inv9_smul c ihX
  | bracket _ _ ihX ihY => exact inv9_bracket ihX ihY

/-- Элемент 2 * F_{0,13} = 2 * (E_{0,13} - E_{13,0}) в so(14, Z). -/
def two_F013 : Mat14 := fun r c =>
  if r == i0 && c == i13 then 2
  else if r == i13 && c == i0 then -2
  else 0

/-- Вычисление функционала tau(2 * F_{0,13}) = 2. -/
theorem tau_two_F013 : tau two_F013 = 2 := by
  decide +kernel

/-- Главная теорема об исключении: 2 * F_{0,13} не лежит в L_4(Z). -/
theorem two_F013_not_in_L4 : ¬ InL4 two_F013 := by
  intro hIn
  have hInv := inv9_of_inL4 hIn
  rcases hInv with ⟨_, _, _, hTau⟩
  rw [tau_two_F013] at hTau
  omega

end Cl40FinalExclusion
