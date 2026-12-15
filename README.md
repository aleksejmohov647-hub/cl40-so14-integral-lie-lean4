# Formal Verification in Lean 4: Compressed Clifford Algebras $\mathrm{Cl}(n, 0)$ and Integral Lie Lattices in $\mathfrak{so}(2^n - 2)$

Pure Lean 4 (`Init` only, zero `Mathlib`, zero `sorry`, zero custom axioms) formalization of the algebraic and combinatorial results from Alexander Kritov's preprint on compressed representations of $\mathrm{Cl}(n, 0)$ ($n \ge 4$ even) in $\mathfrak{so}(2^n - 2)$, jointly developed and verified by **Alexey Mokhov** and **Alexander Kritov** (2026).

All modules are automatically verified via GitHub Actions (`lean` compiler check + zero-`sorry` enforcement).

---

## Repository Structure & Verified Theorems

### 1. Exact Integral Lie Lattice for $n = 4$ ($\dim \mathfrak{so}(14) = 91$)

| Module | Author | Main Verified Results |
| :--- | :--- | :--- |
| `Kritov_11_IntegralLatticeCl40.lean` | A. Mokhov | • Explicit $14 \times 14$ compressed $\mathrm{Cl}(4, 0)$ generators $A_0,\dots,A_3, B_0,\dots,B_3$ with $O(1)$ `Grid14` caching.<br>• Reduction of all 8 generators to 5 generators $\{A_0, A_1, A_2, A_3, B_0\}$ (`B1_in_L5`, `B2_in_L5`, `B3_in_L5`).<br>• Constructive proof that $4 F_{0,13} \in L_5$ (`four_F013_in_L5`). |
| `Kritov_12d_TwoF013NotInL5.lean` | A. Mokhov | • Verification of generator squares (`cl_A_sq`, `cl_B_sq`) and `Invariant9` (`inv9_gens`).<br>• Closure of `Invariant9` under $+, -, \cdot$, and Lie bracket `[X, Y]` (`inv9_comm`, `tau_comm_mod4`).<br>• Lower bound obstruction: $2 F_{0,13} \notin L_5$ (`two_F013_not_in_L5`), proving that division by $2$ in the field-level `seed` lemma is algebraically indispensable over $\mathbb{Z}$. |
| `Cl40_Exact_F013.lean` | A. Kritov | • Equivalence of depth-indexed `InL5 k` and unbounded `InLieSpan5`.<br>• Sharp divisibility criterion: $m F_{0,13} \in L_5 \iff 4 \mid m$ for all $m \in \mathbb{Z}$. |
| `Cl40_Tree256.lean` | A. Kritov | • Spanning-tree propagation across all $\binom{14}{2} = 91$ basis bivectors of $\mathfrak{so}(14)$: $256 F_{u,v} \in L_5$ for all $0 \le u < v \le 13$. |

### 2. General Even Dimension $n \ge 4$ ($N = 2^n - 2 = 2m$)

| Module | Author | Main Verified Results |
| :--- | :--- | :--- |
| `EvenClifford_01a_SumBase.lean` | A. Mokhov | • Arbitrary-dimension $\mathfrak{so}(N)$ commutator algebra over $\mathbb{Z}$ (`bracket_F_adj`, `bracket_F_disjoint`).<br>• Integer Clifford-to-Lie bridge without division by $2$: $2(\Gamma_a \Gamma_b) = [\Gamma_a, \Gamma_b]$ (`clifford_even_is_bracket`).<br>• Paired rotations $H_s(x,y) = F_{x,y} + s F_{\bar{x},\bar{y}}$, path composition `[H_s(x,y), H_t(y,z)] = H_{st}(x,z)` (`bracket_H_path`), and division-free extraction of $2 F_{x,y}$ (`H_plus_add_H_minus`).<br>• Complementary endpoint identity `[H_s(x,y), H_t(y,\bar{x})] = (1 - st)K_x + (t - s)K_y` (`bracket_H_opp`) and exact isolation of $4 K_x = 4 F_{x,\bar{x}}$ (`four_K_from_H_brackets`).<br>• Arbitrary-$m$ complement trace $\tau_m(X) = \sum_{u < m} X_{u, 2m-1-u}$: $\tau_m(H_s(x,y)) = 0$ (`tauM_H_eq_zero`) and $\tau_m(2 K_0) = 2 \not\equiv 0 \pmod 4$ (`two_K0_fails_tauM`).<br>• Unified master certificate `even_clifford_theorem1_algebraic_certificate`. |

---

## Verification

Every `.lean` file compiles standalone with zero external dependencies:

```bash
lean Kritov_11_IntegralLatticeCl40.lean
lean Kritov_12d_TwoF013NotInL5.lean
lean EvenClifford_01a_SumBase.lean
```
