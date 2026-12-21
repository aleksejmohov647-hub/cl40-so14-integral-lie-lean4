# Formal Verification in Lean 4: Compressed Clifford Algebras Cl(n, 0) and Integral Lie Lattices

[![Modules](https://shields.io)](#verified-modules)
[![Dependencies](https://shields.io)](#verified-modules)
[![Axioms](https://shields.io)](#local-build-and-ci)
[![CI](https://github.com)](./.github/workflows/lean.yml)

Authors: Alexander Kritov and Alexey Mokhov.

Standalone Lean 4 formalization built strictly on the core `Init` library (zero Mathlib, zero `sorry`, `admit`, `native_decide`, or custom `axiom` declarations across all 19 root-level `.lean` modules).

## Verified Modules

### 1. Compressed Cl(4, 0) Lattice in so(14) (N = 14, m = 7)

- [`Kritov_01_KernelAndNoGo.lean`](./Kritov_01_KernelAndNoGo.lean) — **Proved:** `compression_defect_equals_two` (each `e_j` drops `compressionDefect = 2` transitions out of the 14D subspace `W`: scalar `1` and pseudoscalar `omega`), `no_global_linearization_at_compression_defect` (`1 * 2 + 2 * |1 - 2| = 2 * 2 + 2 * |2 - 2| = 4` for the model magma `shiftOp`), and `classical_limit_recovers_associativity` at `epsilon = 0`. **Scope / in progress:** the non-cancellativity barrier is proved for the model magma `shiftOp`, not directly for compressed Clifford multiplication.
- [`Kritov_11_IntegralLatticeCl40.lean`](./Kritov_11_IntegralLatticeCl40.lean) — **Proved:** reduces `B1, B2, B3` to the 5 generators `A0..A3, B0` (`B1_in_L5`, `B2_in_L5`, `B3_in_L5`) and proves `four_F013_in_L5` (`4 * F013` in `InLieSpan5`). **Scope / in progress:** establishes only the upper bound `4 * F013`; exclusion of `2 * F013` is proved separately in `Kritov_12d_TwoF013NotInL5.lean` and `Cl40_Exact_F013.lean`.
- [`Kritov_12d_TwoF013NotInL5.lean`](./Kritov_12d_TwoF013NotInL5.lean) — **Proved:** compressed generator squares (`cl_A_sq`, `cl_B_sq`), preservation of `Invariant9` under `+`, `-`, integer scaling, and Lie brackets (`inv9_add`, `inv9_sub`, `inv9_smul`, `inv9_comm`), `two_F013_not_inv9`, and depth-bounded exclusion `two_F013_not_in_L5` (depth `5`). **Scope / in progress:** unbounded depth exclusion is completed in `Cl40_Exact_F013.lean`.
- [`Cl40_Exact_F013.lean`](./Cl40_Exact_F013.lean) — **Proved:** bridges `IntegralLatticeCl40.InLieSpan5` with `Cl40GenCheck.Invariant9` (`five_generators_agree`, `span5_invariant`), proving `multiple_F013_iff` and `exact_F_zero_thirteen` (`m * F 0 13` in `InLieSpan5` iff `4` divides `m` for all `m : Int`), `two_F013_not_in_span5`, and `two_F013_not_in_any_level` for all `k : Nat`. **Scope / in progress:** covers the single complementary direction `F 0 13`; all 91 directions are handled in `Cl40_PairedBridge.lean`.
- [`Cl40_Tree256.lean`](./Cl40_Tree256.lean) — **Proved:** constructs a spanning tree over `Fin 14` (`TreeCertificate.connected`) and proves `all_91_256_in_L5` (`256 * F u v` in `InLieSpan5` for all 91 pairs `u < v`). **Scope / in progress:** uses the non-sharp uniform scale `256` over `Int`; sharp thresholds (`2` vs `4`) are proved in `Cl40_PairedBridge.lean`, and passing to the real Lie span is outside this file.
