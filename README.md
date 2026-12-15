Formal Verification in Lean 4: Compressed Clifford Algebras \(\mathrm{Cl}(n, 0)\) and Integral Lie Lattices in \(\mathfrak{so}(2^n - 2)\)

This repository contains standalone formalizations in Lean 4 (built strictly on the core Init library, with zero Mathlib dependencies, zero sorry placeholders, and zero custom axioms) verifying the algebraic and combinatorial structure of compressed representations of Clifford algebras \(\mathrm{Cl}(n, 0)\) (n ≥ 4 even) inside the Lie algebra \(\mathfrak{so}(2^n - 2)\).

Mathematical Scope

1. Compressed \(\mathrm{Cl}(n, 0)\) Representations and Lie Closure
	• Action of the 2n left and right Clifford multiplication operators on the \((2^n - 2)\)-dimensional subspace of non-trivial basis words (quotienting out the scalar 1 and pseudoscalar ω).
	• Exact integer link between the even Clifford subalgebra \(\mathrm{Cl}^0(n, 0)\) and matrix Lie brackets without division by 2: \(2(\Gamma_a \Gamma_b) = [\Gamma_a, \Gamma_b]\).
2. Integral Lie Lattice Generation over \(\mathbb{Z}\)
	• Composition laws for paired elementary rotations \(H_s(x, y) = F_{x,y} + s F_{\bar{x},\bar{y}}\) (\(s \in \{+1, -1\}\)) along paths and at complementary endpoints.
	• Division-free isolation of \(2F_{x,y}\) for non-complementary pairs and exact coefficient \(4 K_x = 4 F_{x, \bar{x}}\) for complementary pairs.
	• Explicit 5-generator reduction and constructive generation in the n = 4 case (\(\dim \mathfrak{so}(14) = 91\)).
3. Congruence Obstructions and Sharp Lower Bounds
	• Linear and modular congruence invariants (\(\mod 2\) and \(\mod 4\)) preserved under integer Lie brackets.
	• Proof that \(2F_{x,\={x}}\) lies outside the generated integral Lie lattice for all even n ≥ 4, establishing 4 as the sharp integer multiplier on complementary pairs without field division.

Automated Verification

Every commit is automatically checked via GitHub Actions using the standalone lean compiler with strict zero-sorry enforcement.
