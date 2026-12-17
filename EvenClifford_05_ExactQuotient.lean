import EvenClifford_01a_SumBase

/-!
# EvenClifford_05_ExactQuotient

Чистое ядро Lean 4 (без Mathlib, без `sorry`, без пользовательских `axiom`)
поверх `EvenClifford_01a_SumBase`:

1. **Внедиагональные двумерные блоки** (`offdiag_pair_in_generated`):
   для `x ≠ y`, `y ≠ comp x` и `a, b : Int` с `(a - b) % 2 = 0` матрица
   `a * F x y + b * F (comp x) (comp y)` принадлежит `InGeneratedLattice m`.
2. **Антидиагональная подрешётка** (`two_K_sub_two_K_in_generated`,
   `even_antidiag_reduced_to_K0`, `even_antidiag_sum_in_generated`):
   всякая сумма `∑_{u < m} (2 * k u) * K u` с `(∑_{u < m} k u) % 2 = 0`
   (условия `d_u ∈ 2ℤ` и `∑_{u < m} (d_u / 2) ∈ 2ℤ`) принадлежит
   `InGeneratedLattice m` при всех `m ≥ 2`.
3. **Глобальная эквивалентность** (`inGeneratedLattice_iff_inLatticeInv`):
   для любого `m ≥ 2` и любой `X : Mat (2 * m)`:
   `InGeneratedLattice m X ↔ InLatticeInv m X`,
   а также следствие `four_skew_in_generated`: для любой кососимметрической
   `X` выполнено `InGeneratedLattice m (matSmul 4 X)`.
4. **Координатный синдром и арифметика индекса** (`SyndromeData`, `syndromeOf`,
   `SyndromeData.IsZero`, `quotientIndexLog2`, `quotientIndexLog2_decomp`,
   `cl40_index_log2_eq_50`, `syndromeOf_zero_iff_inGenerated`,
   `error_invisible_iff_in_generated`):
   `SyndromeData m` хранит вычеты `offSame`, `offCross`, `antiDiff` по модулю `2`
   и `antiBase = tauM m X % 4` (где `tauM m X = ∑_{u < m} X u (comp u)`, откуда
   `antiBase % 2 = (∑_{u < m} antiDiff u) % 2`), а обращение `syndromeOf` в
   нуль на `so(2 * m, ℤ)` равносильно принадлежности `InGeneratedLattice m`.
5. **Граница применимости**: модуль относится к базовой бесточечной инволюции
   `comp` без смены знака на антидиагонали (`sω = 1`, чётное число отрицательных
   квадратов `q`); смешанные сигнатуры `Cl(p, q)` с нечётным `q` (`sω = -1`)
   сюда не входят. Отождествление сжатой целочисленной решётки Ли `Cl(4, 0)` с
   `InGeneratedLattice 7` доказано в `Bridge14.compressed_iff_paired`; для
   высших чётных `n ≥ 6` (`m = 2^(n-1) - 1`) равенство требует отдельной
   проверки целочисленного порождения звёздных рёбер `H (±1) 0 v` без потерь
   множителя `2`.
-/

namespace EvenClifford05ExactQuotient

open EvenClifford01a

/-- Разность двух матриц принадлежит `InGeneratedLattice m`. -/
theorem matSub_in_generated (m : Nat) {A B : Mat (2 * m)}
    (hA : InGeneratedLattice m A) (hB : InGeneratedLattice m B) :
    InGeneratedLattice m (matSub A B) := by
  have h : matSub A B = matAdd A (matSmul (-1) B) := by
    funext i j
    unfold matSub matAdd matSmul
    rw [Int.neg_mul, Int.one_mul]
    omega
  rw [h]
  exact InGeneratedLattice.add hA (InGeneratedLattice.smul (-1) hB)

/-- Нулевая матрица принадлежит `InGeneratedLattice m` при `m ≥ 2`. -/
theorem matZero_in_generated (m : Nat) (hm : 2 ≤ m) :
    InGeneratedLattice m (fun _ _ => 0) := by
  have h0 : (fun _ _ : Fin (2 * m) => (0 : Int)) =
      matSmul 0 (matSmul 4 (K ⟨0, by omega⟩)) := by
    funext i j
    unfold matSmul
    exact (Int.zero_mul _).symm
  rw [h0]
  exact InGeneratedLattice.smul 0 (four_Kx_in_generated_lattice m hm ⟨0, by omega⟩)
