python3 - <<'PY'
d = chr(36)
gh = "https:/" + "/https://github.com"
sh = "https:/" + "/img.shields.io/badge/"
lean_url = "https:/" + "/lean-lang.org"

text = f"""# Formal Verification in Lean 4: Compressed Clifford Algebras `Cl(n, 0)` and Integral Lie Lattices

[![Build & Check Zero-Sorry]({gh}/actions/workflows/lean.yml/badge.svg)]({gh}/actions/workflows/lean.yml)
[![Lean 4]({sh}Lean_4-Core_Init_Only-2563eb?style=flat-square)]({lean_url})
[![Mathlib]({sh}Mathlib-none-0f766e?style=flat-square)](#local-build--automated-verification)
[![Proof status]({sh}sorry_%2F_custom_axioms-0-16a34a?style=flat-square)](#verified-modules)

[Verified Modules (14)](#verified-modules) · [Mathematical Scope](#mathematical-scope) · [Local Build & CI](#local-build--automated-verification)

> [!TIP]
> **Standalone Lean 4 Formalization:** Built strictly on the core `Init` library — **zero Mathlib dependencies**, **zero `sorry` placeholders**, and **zero custom axioms** across all **14** root-level `.lean` modules.

This repository formally verifies the algebraic, combinatorial, and quotient structure of compressed representations of Clifford algebras `Cl(n, 0)` inside `so(2^n - 2)` for even `n >= 4` (`N = 2m`, `m = 2^(n - 1) - 1`), the general `4 * A` integral Lie lattice sandwich bound, and the odd-`n` block-centralizer classification (`n >= 3`, `n = 3 (mod 4)` and `n = 1 (mod 4)`).

---

## Verified Modules

### 1. Compressed `Cl(4, 0)` Lattice in `so(14)` (`N = 14`, `m = 7`)

| Module File | Mathematical Focus & Formalized Result |
| :--- | :--- |
| [`Kritov_01_KernelAndNoGo.lean`](./Kritov_01_KernelAndNoGo.lean) | **Compression defect & no-go barrier:** Proves `compression_defect_equals_two` (`dim ker = 2` from `Cl(4,0)` to 14D `W`), right-cancellativity obstruction `no_global_linearization_at_compression_defect` at `epsilon = 2`, and associativity recovery at `epsilon = 0` (`classical_limit_recovers_associativity`). |
| [`Kritov_11_IntegralLatticeCl40.lean`](./Kritov_11_IntegralLatticeCl40.lean) | **Upper bound:** Constructive proof (`four_F013_in_L5`) that `4 * F(0,13) in InLieSpan5` in the 14-dimensional compressed representation of `Cl(4,0)`, reducing `B1`, `B2`, `B3` to the 5 generators `A0..A3, B0` via nested Lie brackets. |
| [`Kritov_12d_TwoF013NotInL5.lean`](./Kritov_12d_TwoF013NotInL5.lean) | **Lower bound:** Verifies `cl_A_sq`, `cl_B_sq`, and `Invariant9` preservation under addition, subtraction, integer scaling, and Lie brackets (`inv9_comm`), proving `two_F013_not_inv9` and `two_F013_not_in_L5`. |
| [`Cl40_Exact_F013.lean`](./Cl40_Exact_F013.lean) | **Exact threshold criterion:** Proves `multiple_F013_iff` and `exact_F_zero_thirteen`: `m * F(0,13) in InLieSpan5` iff `4` divides `m` for all `m : Int`, plus `two_F013_not_in_any_level` for every depth `k : Nat`. |
| [`Cl40_Tree256.lean`](./Cl40_Tree256.lean) | **Spanning-tree generation:** Constructive proof (`all_91_256_in_L5`) showing `256 * F(u,v) in InLieSpan5` for all 91 basis pairs `0 <= u < v <= 13` of `so(14)`. |
| [`Cl40_PairedBridge.lean`](./Cl40_PairedBridge.lean) | **Sharp integral multipliers bridge:** Proves `compressed_iff_paired` (`InLieSpan5 X <-> InGeneratedLattice 7 X`), sharp coordinate thresholds `2` (non-complementary) and `4` (complementary) across all 91 pairs (`compressed_threshold`), and common multiplier ideal `4 Z` (`common_multiplier_iff`, `all_91_four`). |
| [`Cl40_08_ExactIndex.lean`](./Cl40_08_ExactIndex.lean) | **Exact lattice index in `so(14)`:** Reduces the 8-generator span `InLieSpan8` to `InLieSpan5` (`eight_iff_five`, `eight_iff_paired`) and builds an explicit bijection between `CompressedQuotient` and `Fin (2 ^ 50)` (`cl40_exact_index`, decimal `1125899906842624`). |

### 2. General Even Dimension `N = 2m` (`m >= 2`), Sandwich Bound & Group Law

| Module File | Mathematical Focus & Formalized Result |
| :--- | :--- |
| [`EvenIntegralLattice.lean`](./EvenIntegralLattice.lean) | **General `4 * A` skew-matrix sandwich:** Proves `inLieSpan_isSkew`, `elemF_comm_adj`, `inLieSpan_four_chain`, `skew_eq_sum_upperPair`, and `sandwich_four_skew`: if `gen` consists of skew matrices and generates `4 * elemF u v` for all `u.val < v.val`, then every skew matrix `A` satisfies `4 * A in InLieSpan gen`. |
| [`EvenClifford_01a_SumBase.lean`](./EvenClifford_01a_SumBase.lean) | **Parametric base (`N = 2m`):** Division-free relation `2 * (Gamma_a * Gamma_b) = [Gamma_a, Gamma_b]`, paired rotation bracket identities, reflection-parity and mod-4 trace invariant `InLatticeInv`, sharp `4 * K_x` vs `2 * K_0` bounds, 16-dimensional `Cl(4,0)` realization (`m = 8`), and star spanning-tree equivalence `inGeneratedLattice_iff_starSpanning`. |
| [`EvenClifford_05_ExactQuotient.lean`](./EvenClifford_05_ExactQuotient.lean) | **Exact quotient & bit syndromes:** Global equivalence `inGeneratedLattice_iff_inLatticeInv`, `four_skew_in_generated`, canonical bit-syndrome encoding `BitSyndrome m` / `packBitSyndrome m` of length `quotientIndexLog2 m = m * m + 1` (`50` at `m = 7`), and canonical representatives `repMatrix m`. |
| [`EvenClifford_06_Bridge.lean`](./EvenClifford_06_Bridge.lean) | **Unified bridge certificate:** Three-way equivalence `StarSpanningLattice m <-> InGeneratedLattice m <-> InLatticeInv m` (`lattice_three_way_iff`), coset classification via `packBitSyndrome`, dimension separation (`m = 4 -> 17`, `m = 7 -> 50`, `m = 8 -> 65`), and one-way inclusion of `cl40LieGens` on `Z^16` into `StarSpanningLattice 8`. |
| [`EvenClifford_07_ExactIndex.lean`](./EvenClifford_07_ExactIndex.lean) | **Exact finite ranking:** Explicit bijections (`rank`, `unrank`, `rank_eq_iff`, `pairedBitsBijection`, `paired_exact_index`) between the additive quotient of skew-symmetric integer matrices modulo `InGeneratedLattice m` and `Fin (2 ^ (m * m + 1))`. |
| [`EvenClifford_08_GroupLawAndHigher.lean`](./EvenClifford_08_GroupLawAndHigher.lean) | **Quotient group law & higher even `n >= 4`:** Carry-coupled addition `syndromeAdd` (`decodeBitSyndrome_matAdd`), element of order `4` (`unitAnti0_order_four`), higher-dimension bounds `higher_even_four_skew` and `higher_even_pair_threshold` for `2 * halfDimEven n = 2 ^ n - 2`, and additive projection `phiZ4` onto `Z / 4Z` (`phiZ4_add_of_tail_even`). |

### 3. Odd-`n` Block Centralizer Classification (`n >= 3`)

| Module File | Mathematical Focus & Formalized Result |
| :--- | :--- |
| [`CliffordOdd_Blocks-v7.lean`](./CliffordOdd_Blocks-v7.lean) | **Odd-`n` block Lie algebras:** Sign classification `volumeEps n = 1` (`n = 3 mod 4`, `so(m) + so(m)`) and `volumeEps n = -1` (`n = 1 mod 4`, `su(m)`), dimension formula `oddLieDimChecked` (`n = 3 -> 6`, `n = 5 -> 224`, `n = 7 -> 3906`), dyadic Lie closure characterization `inDyadicLie_iff_isAdmissibleBlock`, and explicit basis indexing (`listingEpsNegOne`). |

---

## Mathematical Scope

* **Compressed `Cl(n, 0)` Representations and Lie Closure:**
  * Action of the `2n` left and right Clifford multiplication operators on the `(2^n - 2)`-dimensional subspace of non-trivial basis words (quotienting out the scalar `1` and pseudoscalar `omega`).
  * Exact integer identity connecting the even Clifford subalgebra `Cl^0(n, 0)` and matrix commutators without division by `2`:

```text
2 * (Gamma_a * Gamma_b) = [Gamma_a, Gamma_b]
```

* **Integral Lie Lattices, Multipliers, and Quotient Structure over `Z`:**
  * Paired elementary rotations `H_s(x, y) = F(x, y) + s * F(comp x, comp y)` (`s in {{+1, -1}}`) reduce to a star around vertex `0` for all `m >= 2`.
  * Sharp coordinate thresholds: `2 * F(x, y)` for non-complementary pairs (`y != comp x`) and `4 * F(x, comp x)` for complementary pairs across all even `n >= 4`.
  * Exact additive quotient index `2 ^ (m * m + 1)` (`2 ^ 50 = 1125899906842624` for `Cl(4, 0)` in `so(14)`, `m = 7`) with carry extension of exponent `4` (`unitAnti0_order_four`).
* **Odd-`n` Block Centralizer Decomposition (`n >= 3`):**
  * Block matrices `X(H, D) = [[H, eps * D], [D, H]]` commuting with `J = [[0, eps * I_m], [I_m, 0]]` (`J^2 = eps * I_{{2m}}`) decompose via `(H + D, H - D)` for `eps = 1` (`n = 3 mod 4`) and `H + i * D` with `tr(D) = 0` for `eps = -1` (`n = 1 mod 4`).

---

## Local Build & Automated Verification

Every push and pull request to `main` or `master` runs the **Build & Check Zero-Sorry** workflow (`.github/workflows/lean.yml`), which downloads Lean 4, rejects any `sorry` or custom `axiom`, resolves `import` dependencies recursively into `build/*.olean`, and writes a verification summary to the GitHub Actions job summary.

To run the exact same check locally:

```bash
mkdir -p build

build_module() {{
  local mod="{d}1"
  local src="{d}{{mod}}.lean"
  local out="build/{d}{{mod}}.olean"

  [ -f "{d}src" ] || return 0
  [ -f "{d}out" ] && return 0

  for dep in {d}(grep -E '^[[:space:]]*import[[:space:]]+' "{d}src" | awk '{{print {d}2}}'); do
    build_module "{d}dep"
  done

  echo "Verifying {d}src..."
  LEAN_PATH=build lean -o "{d}out" "{d}src"
}}

for file in {d}(find . -maxdepth 1 -name "*.lean" | sed 's|^\\./||' | sort); do
  build_module "{d}{{file%.lean}}"
done
```
"""

open("README.md", "w", encoding="utf-8").write(text)
print("OK, bytes:", len(text.encode("utf-8")))
PY
