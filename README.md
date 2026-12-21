# $\fcolorbox{#cf222e}{#fff5f5}{\textsf{Formal Verification in Lean 4: Compressed Cl(n, 0) and Integral Lie Lattices}}$

[$\fcolorbox{#1a7f37}{#dafbe1}{\textsf{Verified Modules (19)}}$](#verified-modules)
[$\fcolorbox{#1a7f37}{#dafbe1}{\textsf{Key Theorem Signatures}}$](#key-theorem-signatures)
[$\fcolorbox{#1a7f37}{#dafbe1}{\textsf{Mathematical Scope}}$](#mathematical-scope)
[$\fcolorbox{#1a7f37}{#dafbe1}{\textsf{CI Workflow (lean.yml)}}$](./.github/workflows/lean.yml)

Authors: Alexander Kritov and Alexey Mokhov.

$\fcolorbox{#0969da}{#ddf4ff}{\textsf{Standalone Lean 4 (Init only): zero Mathlib, zero sorry, admit, native\_decide, or custom axiom across 19 modules.}}$

## $\fcolorbox{#cf222e}{#fff5f5}{\textsf{Verified Modules}}$

### $\fcolorbox{#cf222e}{#fff5f5}{\textsf{1. Compressed Cl(4, 0) Lattice in so(14) (N = 14, m = 7)}}$

- [`Kritov_01_KernelAndNoGo.lean`](./Kritov_01_KernelAndNoGo.lean)
  $\fcolorbox{#0969da}{#f0f8ff}{\textsf{Proved: compression\_defect\_equals\_two (defect = 2 on 14D W), no\_global\_linearization\_at\_compression\_defect, classical\_limit.}}$
  In progress / scope: the non-cancellativity barrier is proved for the model magma `shiftOp`, not directly for compressed Clifford multiplication.
- [`Kritov_11_IntegralLatticeCl40.lean`](./Kritov_11_IntegralLatticeCl40.lean)
  $\fcolorbox{#0969da}{#f0f8ff}{\textsf{Proved: B1\_in\_L5, B2\_in\_L5, B3\_in\_L5 (5-generator reduction) and four\_F013\_in\_L5 (4 * F013 in InLieSpan5).}}$
  In progress / scope: upper bound `4 * F013` only; exclusion of `2 * F013` is proved separately in `Kritov_12d_TwoF013NotInL5.lean` and `Cl40_Exact_F013.lean`.
- [`Kritov_12d_TwoF013NotInL5.lean`](./Kritov_12d_TwoF013NotInL5.lean)
  $\fcolorbox{#0969da}{#f0f8ff}{\textsf{Proved: cl\_A\_sq, cl\_B\_sq, Invariant9 closure (inv9\_add, inv9\_sub, inv9\_smul, inv9\_comm), two\_F013\_not\_in\_L5 (depth 5).}}$
  In progress / scope: unbounded depth exclusion is completed in `Cl40_Exact_F013.lean`.
- [`Cl40_Exact_F013.lean`](./Cl40_Exact_F013.lean)
  $\fcolorbox{#0969da}{#f0f8ff}{\textsf{Proved: five\_generators\_agree, span5\_invariant, multiple\_F013\_iff, exact\_F\_zero\_thirteen (4 divides m), two\_F013\_not\_in\_any\_level.}}$
  In progress / scope: covers the single complementary direction `F 0 13`; all 91 directions are handled in `Cl40_PairedBridge.lean`.
- [`Cl40_Tree256.lean`](./Cl40_Tree256.lean)
  $\fcolorbox{#0969da}{#f0f8ff}{\textsf{Proved: TreeCertificate.connected and all\_91\_256\_in\_L5 (256 * F u v in InLieSpan5 for all 91 pairs u < v).}}$
  In progress / scope: non-sharp uniform scale `256` over `Int`; sharp thresholds (`2` vs `4`) are in `Cl40_PairedBridge.lean`, real span is outside this file.
