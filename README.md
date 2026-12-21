> [!IMPORTANT]
> # Formal Verification in Lean 4: Compressed Cl(n, 0) and Integral Lie Lattices

> [!TIP]
> [Verified Modules (20)](#verified-modules) | [Key Theorem Signatures](#key-theorem-signatures) | [Mathematical Scope](#mathematical-scope) | [CI Workflow (lean.yml)](./.github/workflows/lean.yml) | [License (MIT)](#license)

Authors: Alexander Kritov and Alexey Mokhov.

> [!NOTE]
> Standalone Lean 4 (`Init` only): zero Mathlib, zero `sorry`, `admit`, `native_decide`, or custom `axiom` across all 20 root-level `.lean` modules.

## Verified Modules

> [!IMPORTANT]
> ### 1. Compressed Cl(4, 0) Lattice in so(14) (`N = 14`, `m = 7`)

> [!NOTE]
> **[`Kritov_01_KernelAndNoGo.lean`](./Kritov_01_KernelAndNoGo.lean)**
>
> **Proved:** `compression_defect_equals_two` (each `e_j` drops `compressionDefect = 2` transitions out of the 14D subspace `W`: scalar `1` and pseudoscalar `omega`), `no_global_linearization_at_compression_defect` (failure of right-cancellativity at `epsilon = 2` for the model magma `shiftOp`), and `classical_limit_recovers_associativity` at `epsilon = 0`.
>
> **In progress / scope:** the non-cancellativity barrier is proved for the model magma `shiftOp`, not directly for compressed Clifford multiplication.

> [!TIP]
> **[`Kritov_11_IntegralLatticeCl40.lean`](./Kritov_11_IntegralLatticeCl40.lean)**
>
> **Proved:** reduces `B1, B2, B3` to the 5 generators `A0..A3, B0` (`B1_in_L5`, `B2_in_L5`, `B3_in_L5`) and proves `four_F013_in_L5` (`4 * F013` in `InLieSpan5`).
>
> **In progress / scope:** upper bound `4 * F013` only; exclusion of `2 * F013` is proved separately in `Kritov_12d_TwoF013NotInL5.lean` and `Cl40_Exact_F013.lean`.

> [!NOTE]
> **[`Kritov_12d_TwoF013NotInL5.lean`](./Kritov_12d_TwoF013NotInL5.lean)**
>
> **Proved:** compressed generator squares (`cl_A_sq`, `cl_B_sq`), preservation of `Invariant9` under `+`, `-`, integer scaling, and Lie brackets (`inv9_add`, `inv9_sub`, `inv9_smul`, `inv9_comm`), `two_F013_not_inv9`, and depth-bounded exclusion `two_F013_not_in_L5` (depth `5`).
>
> **In progress / scope:** unbounded depth exclusion is completed in `Cl40_Exact_F013.lean`.

> [!TIP]
> **[`Cl40_Exact_F013.lean`](./Cl40_Exact_F013.lean)**
>
> **Proved:** `five_generators_agree`, `span5_invariant`, `multiple_F013_iff`, `exact_F_zero_thirteen` (`4` divides `m` for all `m : Int`), `two_F013_not_in_span5`, and `two_F013_not_in_any_level` for all `k : Nat`.
>
> **In progress / scope:** covers the single complementary direction `F 0 13`; all 91 directions are handled in `Cl40_PairedBridge.lean`.
> [!NOTE]
> **[`Cl40_Tree256.lean`](./Cl40_Tree256.lean)**
>
> **Proved:** `TreeCertificate.connected` and `all_91_256_in_L5` (`256 * F u v` in `InLieSpan5` for all 91 pairs `u < v`).
>
> **In progress / scope:** uses the non-sharp uniform scale `256` over `Int`; sharp thresholds (`2` vs `4`) are in `Cl40_PairedBridge.lean`, and passing to the real Lie span is outside this file.

> [!TIP]
> **[`Cl40_PairedBridge.lean`](./Cl40_PairedBridge.lean)**
>
> **Proved:** `compressed_iff_paired` (`InLieSpan5 X` iff `InGeneratedLattice 7 X`), sharp coordinate thresholds `2` (non-complementary) and `4` (complementary) across all 91 directions (`paired_threshold_even`, `paired_threshold`, `compressed_threshold`), and common multiplier ideal `4 Z` (`common_multiplier_iff`, `all_91_four`).
>
> **In progress / scope:** covers integer matrices only; the real Lie-algebra isomorphism and general Clifford dimension are outside this file.

> [!NOTE]
> **[`Cl40_08_ExactIndex.lean`](./Cl40_08_ExactIndex.lean)**
>
> **Proved:** reduces the 8-generator span `InLieSpan8` to `InLieSpan5` (`eight_iff_five`, `eight_iff_paired`) and constructs an explicit bijection `compressedBijection` between `CompressedQuotient` and `Fin (2 ^ 50)` (`cl40_exact_index`, `cl40_exact_index_decimal`, decimal `1125899906842624`).
>
> **In progress / scope:** establishes a set-level bijection of additive cosets; the abelian group structure is analyzed in `EvenClifford_08_GroupLawAndHigher.lean`, `EvenClifford_10_GroupIso.lean`, and `EvenClifford_12_Z4Bridge.lean`.

> [!TIP]
> **[`Cl40_Theorem2_MinGen.lean`](./Cl40_Theorem2_MinGen.lean)**
>
> **Proved:** enumerates all `256` subsets of `{A0..A3, B0..B3}` (`theorem2_counts`: `65 = 3 ^ 4 - 2 ^ 4` generating subsets, minimum size `5 = 4 + 1`, `32 = 4 * 2 ^ 3` minimal generating subsets; `minimal_iff_size_five`, `no_generating_subset_le_four`, `refMask5_is_minimal_generating`), plus Lie-bracket closure of `PreservesBit` and `CommutesWith` (`isSkew_comm`, `preservesBit_comm`, `commutesWith_comm`).
>
> **In progress / scope:** bracket closure is proved for arbitrary `X, Y, S : Mat14` without instantiating the concrete matrices `A_j, B_j` or `D_J T` inside this module.

> [!IMPORTANT]
> ### 2. General Even Dimension N = 2m (`m >= 2`), Sandwich Bound and Group Law
