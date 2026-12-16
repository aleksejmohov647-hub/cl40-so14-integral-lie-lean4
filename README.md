# Formal Verification in Lean 4: Compressed Clifford Algebras Cl(n, 0) and Integral Lie Lattices in so(2^n - 2)
# Formal Verification in Lean 4: Compressed Clifford Algebras Cl(n, 0) and Integral Lie Lattices in so(2^n - 2)

> [!TIP]
> **Standalone Lean 4 Formalization:** Built strictly on the core `Init` library — **zero Mathlib dependencies**, **zero `sorry` placeholders**, and **zero custom axioms**.

This repository verifies the algebraic and combinatorial structure of compressed representations of Clifford algebras `Cl(n, 0)` (`n >= 4` even) inside the Lie algebra `so(2^n - 2)`.




> [!TIP]
> **Standalone Lean 4 Formalization:** Built strictly on the core `Init` library — **zero Mathlib dependencies**, **zero `sorry` placeholders**, and **zero custom axioms**.

This repository verifies the algebraic and combinatorial structure of compressed representations of Clifford algebras `Cl(n, 0)` (`n >= 4` even) inside the Lie algebra `so(2^n - 2)`.

---

## Verified Modules

| Module File | Mathematical Focus & Formalized Result |
| :--- | :--- |
| [`Kritov_01_KernelAndNoGo.lean`](./Kritov_01_KernelAndNoGo.lean) | **Kernel & No-Go Foundations:** Structural kernel properties and obstruction theorems for compressed Clifford generators and integral Lie sublattices. |
| [`Kritov_11_IntegralLatticeCl40.lean`](./Kritov_11_IntegralLatticeCl40.lean) | **Upper bound:** Constructive proof that `4 * F(0,13) in L_5` in the 14-dimensional compressed representation of `Cl(4,0)`, reducing all 8 generators `A_0..A_3, B_0..B_3` to 5 generators via nested Lie brackets. |
| [`Kritov_12d_TwoF013NotInL5.lean`](./Kritov_12d_TwoF013NotInL5.lean) | **Lower bound:** Proof that `2 * F(0,13) not in L_5` via the reflection-parity and mod-4 antidiagonal trace invariant (`Invariant9`). |
| [`Cl40_Exact_F013.lean`](./Cl40_Exact_F013.lean) | **Exact threshold criterion:** Unified necessary and sufficient condition: `m * F(0,13) in L_5` if and only if `4` divides `m`, for all integers `m`. |
| [`Cl40_Tree256.lean`](./Cl40_Tree256.lean) | **Spanning-tree generation:** Constructive generation showing `256 * F(u,v) in L_5` for all 91 basis pairs `0 <= u < v <= 13` of `so(14)`. |
| [`Cl40_PairedBridge.lean`](./Cl40_PairedBridge.lean) | **Sharp integral multipliers bridge:** Connects the 14-dimensional compressed representation of `Cl(4,0)` (`m = 7`) to the abstract paired-rotations lattice, establishing minimal integer multipliers `2` (non-complementary) and `4` (complementary) across all 91 basis rotations of `so(14)` with a sharp uniform multiplier of `4`. |
| [`EvenClifford_01a_SumBase.lean`](./EvenClifford_01a_SumBase.lean) | **General even dimension `N = 2m` (`m >= 1`):** Parametric inductive proof of mod-4 antidiagonal trace invariance, the exact `4 * K_0` threshold, and star spanning-tree reduction without `decide`. |

---

## Mathematical Scope

* **Compressed `Cl(n, 0)` Representations and Lie Closure:**
  * Action of the `2n` left and right Clifford multiplication operators on the `(2^n - 2)`-dimensional subspace of non-trivial basis words (quotienting out the scalar `1` and pseudoscalar `omega`).
  * Exact integer link between the even Clifford subalgebra `Cl^0(n, 0)` and matrix Lie brackets without division by 2:

```text
2 * (Gamma_a * Gamma_b) = [Gamma_a, Gamma_b]
```

* **Integral Lie Lattice Generation over `Z`:**
  * Composition laws for paired elementary rotations `H_s(x, y) = F(x, y) + s * F(comp x, comp y)` (`s in {+1, -1}`) along paths and at complementary endpoints.
  * Division-free isolation of `2 * F(x, y)` for non-complementary pairs and exact coefficient `4 * K_x = 4 * F(x, comp x)` for complementary pairs.
  * Explicit 5-generator reduction and sharp multiplier `4` across all 91 basis elements in the `n = 4` case (`dim so(14) = 91`).

* **Congruence Obstructions and Sharp Lower Bounds:**
  * Linear and modular congruence invariants (`mod 2` and `mod 4`) preserved under integer Lie brackets.
  * Proof that `2 * F(x, comp x)` lies outside the generated integral Lie lattice for all even `n >= 4`, establishing **`4`** as the sharp integer multiplier on complementary pairs without field division.

---

## Local Build & Automated Verification

Every commit is automatically checked via **GitHub Actions** using the standalone `lean` compiler with `-DwarningAsError=true` and strict zero-`sorry` / zero-axiom enforcement. To verify all 7 modules locally:

```bash
mkdir -p build

# 1. Verify standalone base and foundation modules
lean -DwarningAsError=true -o build/EvenClifford_01a_SumBase.olean EvenClifford_01a_SumBase.lean
lean -DwarningAsError=true -o build/Kritov_01_KernelAndNoGo.olean Kritov_01_KernelAndNoGo.lean

# 2. Compile upper and lower bound modules into .olean artifacts
lean -DwarningAsError=true -o build/Kritov_11_IntegralLatticeCl40.olean Kritov_11_IntegralLatticeCl40.lean
lean -DwarningAsError=true -o build/Kritov_12d_TwoF013NotInL5.olean Kritov_12d_TwoF013NotInL5.lean

# 3. Verify exact criterion, 91-basis spanning tree, and sharp paired bridge
LEAN_PATH=build lean -DwarningAsError=true Cl40_Exact_F013.lean
LEAN_PATH=build lean -DwarningAsError=true Cl40_Tree256.lean
LEAN_PATH=build lean -DwarningAsError=true Cl40_PairedBridge.lean
```
