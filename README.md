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
> [!NOTE]
> **[`EvenIntegralLattice.lean`](./EvenIntegralLattice.lean)**
>
> **Proved:** `inLieSpan_isSkew`, `elemF_comm_adj`, `inLieSpan_four_chain`, `skew_eq_sum_upperPair`, and `sandwich_four_skew` (any skew generating set `gen` producing `4 * elemF u v` for all `u.val < v.val` contains `4 * A` for every skew matrix `A`).
>
> **In progress / scope:** assumes `4 * elemF u v` is already generated; constructing those elements from concrete Clifford generators is handled in separate modules.

> [!TIP]
> **[`EvenClifford_01a_SumBase.lean`](./EvenClifford_01a_SumBase.lean)**
>
> **Proved:** division-free relation `2 * (Gamma_a * Gamma_b) = [Gamma_a, Gamma_b]` (`clifford_even_is_bracket`), paired rotation bracket laws (`bracket_H_path`, `four_K_from_H_brackets`), invariant `InLatticeInv`, `4 * K_x` vs `2 * K_0` bounds, 16D `Cl(4, 0)` lower bound (`cl40_lie_lattice_lower_bound`), and star equivalence `inGeneratedLattice_iff_starSpanning`.
>
> **In progress / scope:** uses the base involution `comp` (`s_omega = 1`, even number of negative squares); mixed signatures with `s_omega = -1` are outside this module.

> [!NOTE]
> **[`EvenClifford_05_ExactQuotient.lean`](./EvenClifford_05_ExactQuotient.lean)**
>
> **Proved:** `inGeneratedLattice_iff_inLatticeInv` (`m >= 2`), `four_skew_in_generated`, canonical bit-syndrome encoding `BitSyndrome m` and flat bit packing `packBitSyndrome m` of length `quotientIndexLog2 m = m * m + 1` (`50` at `m = 7`), canonical representatives `repMatrix m`, and coset classification `decodeBitSyndrome_eq_iff_coset`.
>
> **In progress / scope:** applies to the base involution `comp` (`s_omega = 1`); mixed signatures with `s_omega = -1` and integer generation of star edges `H (+-1) 0 v` for even `n >= 6` are outside this module.

> [!TIP]
> **[`EvenClifford_06_Bridge.lean`](./EvenClifford_06_Bridge.lean)**
>
> **Proved:** three-way equivalence `StarSpanningLattice m`, `InGeneratedLattice m`, and `InLatticeInv m` (`lattice_three_way_iff`), coset classification via `packBitSyndrome` (`skew_coset_iff_packBitSyndrome_decode_eq`, `exact_quotient_bridge_certificate`), dimension separation (`index_log2_dimensions`: `m = 4 -> 17`, `m = 7 -> 50`, `m = 8 -> 65`), and one-way inclusion `cl40_16x16_into_starSpanning`.
>
> **In progress / scope:** the inclusion of the 10 generators `cl40LieGens` on `Z^16` into `StarSpanningLattice 8` is strictly one-way; the reverse inclusion is neither claimed nor proved.

> [!NOTE]
> **[`EvenClifford_07_ExactIndex.lean`](./EvenClifford_07_ExactIndex.lean)**
>
> **Proved:** explicit two-sided inverses (`rank`, `unrank`, `rank_eq_iff`, `pairedBitsBijection`, `pairedBijection`, `paired_exact_index`) between the additive quotient `PairedQuotient m hm` of `2m x 2m` skew integer matrices modulo `InGeneratedLattice m` and `Fin (2 ^ (m * m + 1))` for `m >= 2`.
>
> **In progress / scope:** constructs set-level bijections of cosets; no bitwise group operation is asserted in this module.
> [!TIP]
> **[`EvenClifford_08_GroupLawAndHigher.lean`](./EvenClifford_08_GroupLawAndHigher.lean)**
>
> **Proved:** carry-coupled addition `syndromeAdd` (`decodeBitSyndrome_matAdd`), element of order 4 (`unitAnti0_order_four`), abstract paired thresholds `higher_even_four_skew` and `higher_even_pair_threshold` at `m = halfDimEven n = 2 ^ (n - 1) - 1` (`n >= 4`), and additive projection `phiZ4` (`phiZ4_add_of_tail_even`).
>
> **In progress / scope:** concrete matrices `compGenA` and `compGenB` are defined, but proving they generate `InGeneratedLattice (halfDimEven n)` for even `n >= 6` remains open.

> [!NOTE]
> **[`EvenClifford_10_GroupIso.lean`](./EvenClifford_10_GroupIso.lean)**
>
> **Proved:** coordinate model `AbelianModel m` with `z2SlotCount m = m * m - 1` boolean slots (`48` slots and `4 * 2 ^ 48 = 2 ^ 50` at `m = 7`), mutual inverses `modelToSyndrome_syndromeToModel` and `syndromeToModel_modelToSyndrome`, `matrixToModel_eq_iff_coset`, `matrixToModel_z2_add`, and mod-4 addition laws for `z4Invariant` with defect `tailAntiCarry` (`z4Invariant_zero`, `z4Invariant_matAdd_general`, `z4Invariant_matAdd_of_tail_even`, `group_model_certificate`, `cl40_elementary_divisors_summary`).
>
> **In progress / scope:** unconditional additivity on `matrixToModel` holds on the `Z / 2Z` slots, while the `Z / 4Z` law with defect `tailAntiCarry` is formulated on `z4Invariant`; the bridge to `matrixToModel.z4` and the defect-free linear projection `tauMod4Hom` are proved in `EvenClifford_12_Z4Bridge.lean`.

> [!TIP]
> **[`EvenClifford_11a_TailCarry.lean`](./EvenClifford_11a_TailCarry.lean)**
>
> **Proved:** multiplication-free parity and carry helpers (`parityNat`, `parityBool`, `bitCarryMod4`, `parityFin4`), lift identity `parityNat_add_lift`, 2-cocycle associativity mod 4 (`bitCarryMod4_cocycle_mod4`), negation identity `bitCarryMod4_neg_self`, and window sums `tailParitySum` / `tailCarrySum` (`EvenClifford11b`, `EvenClifford11c`).
>
> **In progress / scope:** provides standalone arithmetic cocycle lemmas on `Nat -> Int`; matrix-level coupling is performed in `EvenClifford_10_GroupIso.lean`.

> [!NOTE]
> **[`EvenClifford_12_Z4Bridge.lean`](./EvenClifford_12_Z4Bridge.lean)**
>
> **Proved:** head/tail split `antiParitySum_eq_head_add_tail`, exact identification `(matrixToModel m hm X).z4 = z4Invariant m X` for all `1 <= m` (`matrixToModel_z4_eq_z4Invariant`), unconditionally additive mod-4 map `tauMod4Hom` (`tauMod4Hom_matAdd`) and `groupHomModel` (`groupHomModel_matAdd`), universal defect-free map `universalHomModel` storing direct tail bits `antiBit u` (`1 <= u < m`) for both even and odd `m >= 1` (`universalHomModel_matAdd`, `head_even_of_tau_and_tail_even`), syndrome kernel characterization (`universalHomModel_eq_zero_iff_syndrome`), kernel equivalence with `matrixToModel` (`universalHomModel_eq_zero_iff_matrixToModel_eq_zero`), and `universalHomModel_z2AntiDiff_zero`.
>
> **In progress / scope:** explicit surjectivity onto the image subspace (`z2AntiDiff 0 = false`, cardinality `2 ^ (m * m + 1)`) and a standalone coset-difference restatement via `InGeneratedLattice m (matSub X Y)` are not yet stated as separate theorems in this module.
> [!IMPORTANT]
> ### 3. Odd-n Block Centralizer Classification (`n >= 3`)

> [!NOTE]
> **[`CliffordOdd_Blocks-v7.lean`](./CliffordOdd_Blocks-v7.lean)**
>
> **Proved:** sign classification `volumeEps n = 1` (`n = 3 mod 4`) and `volumeEps n = -1` (`n = 1 mod 4`), dimension benchmarks `oddLieDimChecked` (`n = 3 -> 6`, `n = 5 -> 224`, `n = 7 -> 3906`), dyadic closure equivalence `CliffordOddStep20b2.inDyadicLie_iff_isAdmissibleBlock`, and explicit basis indexing `CliffordOddStep23d.listingEpsNegOne`.
>
> **In progress / scope:** assumes generator admissibility, upper skew rotations, and one off-diagonal seed as hypotheses, and allows exact halving (`InDyadicLie.half`).

> [!TIP]
> **[`OddBlockGeneration.lean`](./OddBlockGeneration.lean)**
>
> **Proved:** discharges all three hypotheses of `CliffordOddStep20b2.inDyadicLie_iff_isAdmissibleBlock` for odd `n >= 3` (`d = n - 1` even) from the `2n` generators (`OddConcrete.hgen`, `OddBoundary.singleton_mem`, `OddTree.hskew_of_cube`, `OddUpper.all_skew`, `OddConcrete.hskew`, `OddSeed.seed_of_isolated`, `OddConcrete.hseed`), proving `OddConcrete.odd_closure`.
>
> **In progress / scope:** closure is proved in the dyadic model `InDyadicLie` (with `InDyadicLie.half`), not in the pure integer span without halving.

> [!NOTE]
> **[`OddWordBridge.lean`](./OddWordBridge.lean)**
>
> **Proved:** entrywise identification on the punctured `(d + 1)`-cube (excluding masks `0` and `2 ^ (d + 1) - 1`) after diagonal phase conjugation by `i` and signed pairing (`OddMasks.word_range`, `OddMasks.word_injective`, `OddMasks.flip_low`, `OddMasks.flip_top`, `OddTransfer.paired_eq` with zero imaginary parts, `OddTransfer.odd_word_closure`, `OddTransfer.split_image`, `OddTransfer.unitary_image`).
>
> **In progress / scope:** uses `InDyadicLie` with exact halving, requires a factor of `2` for arbitrary integer targets `(U, V)` in `split_image` (`n = 3 mod 4`), and does not construct a real `LieEquiv`.

> [!IMPORTANT]
> ## Key Theorem Signatures

> [!NOTE]
> - `Cl40ExactIndex.cl40_exact_index : HasSize CompressedQuotient (2 ^ 50)`
> - `Bridge14.compressed_threshold (x y : Fin 14) (hxy : x ≠ y) (d : Int) : InLieSpan5 (IntegralLatticeCl40.matSmul d (IntegralLatticeCl40.F x y)) ↔ (if x.val + y.val = 13 then (4 : Int) else 2) ∣ d`
> - `Cl40Theorem2.theorem2_counts : count256 isGeneratingMask = 65 ∧ count256 (fun m => isGeneratingMask m && (maskCard m == 5)) = 32 ∧ 3 ^ 4 - 2 ^ 4 = 65 ∧ 4 * 2 ^ (4 - 1) = 32`
> - `EvenIntegralLattice.sandwich_four_skew` — skew generating set containing `matScale 4 (elemF u v)` (`u.val < v.val`) contains `matScale 4 A` for every skew matrix `A`.
> - `EvenClifford10GroupIso.group_model_certificate (m : Nat) (hm : 2 ≤ m)` — packages `z2SlotCount m = m * m - 1`, mutual inverses, coset equivalence, `Z / 2Z` additivity, and `z4Invariant` laws with defect `tailAntiCarry`.
> - `EvenClifford11a.parityNat_add_lift (x y : Int) : parityNat x + parityNat y = parityNat (x + y) + bitCarryMod4 x y`
> - `EvenClifford12Z4Bridge.universalHomModel_eq_zero_iff_matrixToModel_eq_zero (m : Nat) (hm : 1 ≤ m) (X : Mat (2 * m)) : universalHomModel m hm X = AbelianModel.zero m ↔ matrixToModel m hm X = AbelianModel.zero m`
> - `OddTransfer.odd_word_closure {n : Nat} (hn : 3 ≤ n) (ho : n%2 = 1) (X : BlockHD (pairCount n)) : CliffordOddStep02.CliffordOddStep03.InDyadicLie (volumeEps n) (fromWords n) X ↔ IsAdmissibleBlock (volumeEps n) X`

> [!TIP]
> ## Mathematical Scope

> [!NOTE]
> Even dimensions (`n >= 4`, `N = 2m`) are proved over `Int` without halving for the base involution `comp` (`s_omega = 1`); concrete compressed generation is bridged at `m = 7` (`Cl(4, 0)` in `so(14)`), while higher even `n >= 6` remain open for concrete generators `compGenA` / `compGenB`. On the quotient model, `EvenClifford_12_Z4Bridge.lean` constructs an unconditionally additive map `universalHomModel` (storing `tauM m X % 4` and direct tail bits `1 <= u < m`) whose kernel matches `matrixToModel` for both even and odd `m >= 1`; explicit surjectivity onto the image subspace (`z2AntiDiff 0 = false`) is not yet formalized as a standalone lemma. Odd dimensions (`n >= 3`) are proved in the dyadic closure model `InDyadicLie` with exact halving and without constructing a real `LieEquiv`.
> [!IMPORTANT]
> ## Local Build and CI

> [!TIP]
> [Open GitHub Actions Workflow (lean.yml)](./.github/workflows/lean.yml)

> [!NOTE]
> Every push and pull request to `main` or `master` runs `.github/workflows/lean.yml`, rejects `sorry`, `admit`, `native_decide`, and custom `axiom` declarations, builds all 20 root `.lean` modules in topological import order into `build/*.olean`, and checks `#print axioms` against `sorryAx`, `ofReduceBool`, and `trustCompiler`. Locally, compile in topological order with `LEAN_PATH=build lean -o build/Module.olean Module.lean`.

> [!IMPORTANT]
> ## Repository Info and Citation

> [!TIP]
> [Back to Top](#formal-verification-in-lean-4-compressed-cln-0-and-integral-lie-lattices) | [Verified Modules (20)](#verified-modules) | [Key Theorem Signatures](#key-theorem-signatures) | [CI Workflow (lean.yml)](./.github/workflows/lean.yml) | [License (MIT)](#license) | [Issues](./../../issues) | [Zenodo DOI 10.5281/zenodo.25500998](https://doi.org/10.5281/zenodo.25500998)

> [!NOTE]
> **Authors:** Alexander Kritov and Alexey Mokhov.
> **Verification baseline:** 20 standalone Lean 4 modules (`Init` only, no Mathlib), verified commit `f762088e7775175aa78c2809941c32ce78f40d37` (short `f762088`).
> **Archive:** Zenodo Version 1.2.0 (December 21, 2026), DOI `10.5281/zenodo.25500998`.
> **License:** [MIT License](./LICENSE), Copyright (c) 2026 Alexander Kritov and Alexey Mokhov.

~~~bibtex
@misc{kritov_mokhov_cl40_lean4,
  author       = {Kritov, Alexander and Mokhov, Alexey},
  title        = {The Integral Lie Lattice of Compressed Clifford Multiplication in Cl(4, 0) -- A Lean 4 Formalization},
  year         = {2026},
  version      = {1.2.0},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25500998},
  url          = {https://doi.org/10.5281/zenodo.25500998}
}
~~~


> [!TIP]
> ## License

> [!NOTE]
> ```text
> MIT License
>
> Copyright (c) 2026 Alexander Kritov and Alexey Mokhov
>
> Permission is hereby granted, free of charge, to any person obtaining a copy
> of this software and associated documentation files (the "Software"), to deal
> in the Software without restriction, including without limitation the rights
> to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
> copies of the Software, and to permit persons to whom the Software is
> furnished to do so, subject to the following conditions:
>
> The above copyright notice and this permission notice shall be included in all
> copies or substantial portions of the Software.
>
> THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
> IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
> FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
> AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
> LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
> OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
> SOFTWARE.
> ```


