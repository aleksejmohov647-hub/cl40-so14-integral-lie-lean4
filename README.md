Извини за сбой с разметкой. Вот часть 1 из 2 — без картинок и без лишних обёрток (внутри sandwich_four_skew использую Nat.lt вместо угловых скобок, чтобы парсер ничего не резал):

Formal Verification in Lean 4: Compressed Clifford Algebras Cl(n, 0) and Integral Lie Lattices

Build & Check Zero-Sorry · Lean 4 (Init only) · Zero Mathlib · Zero sorry · Zero custom axioms
Verified Modules (15) · Key Theorem Signatures · Mathematical Scope · Local Build & CI
Tip
Standalone Lean 4 Formalization: Built strictly on the core Init library — zero Mathlib dependencies, zero sorry placeholders, and zero custom axioms across all 15 root-level .lean modules.
This repository formally verifies the algebraic, combinatorial, and quotient structure of compressed representations of Clifford algebras Cl(n, 0) inside so(2^n - 2) for even n >= 4 (N = 2m, m = 2^(n - 1) - 1), the general 4 * A integral Lie lattice sandwich bound, and the odd-n block-centralizer classification (n >= 3, n = 3 (mod 4) and n = 1 (mod 4)).

Verified Modules


1. Compressed Cl(4, 0) Lattice in so(14) (N = 14, m = 7)


Module File	Mathematical Focus & Formalized Result
Kritov_01_KernelAndNoGo.lean	Compression defect & no-go barrier: Proves compression_defect_equals_two (dim ker = 2 from Cl(4, 0) to 14D W), right-cancellativity obstruction no_global_linearization_at_compression_defect at epsilon = 2, and associativity recovery at epsilon = 0 (classical_limit_recovers_associativity).
Kritov_11_IntegralLatticeCl40.lean	Upper bound: Constructive proof (four_F013_in_L5) that 4 * F(0, 13) in InLieSpan5 in the 14-dimensional compressed representation of Cl(4, 0), reducing B1, B2, B3 to the 5 generators A0..A3, B0 via nested Lie brackets.
Kritov_12d_TwoF013NotInL5.lean	Lower bound: Verifies cl_A_sq, cl_B_sq, and Invariant9 preservation under addition, subtraction, integer scaling, and Lie brackets (inv9_comm), proving two_F013_not_inv9 and two_F013_not_in_L5.
Cl40_Exact_F013.lean	Exact threshold criterion: Proves multiple_F013_iff and exact_F_zero_thirteen: m * F(0, 13) in InLieSpan5 iff 4 divides m for all m : Int, plus two_F013_not_in_any_level for every depth k : Nat.
Cl40_Tree256.lean	Spanning-tree generation: Constructive proof (all_91_256_in_L5) showing 256 * F(u, v) in InLieSpan5 for all 91 basis pairs 0 <= u < v <= 13 of so(14).
Cl40_PairedBridge.lean	Sharp integral multipliers bridge: Proves compressed_iff_paired (InLieSpan5 X <-> InGeneratedLattice 7 X), sharp coordinate thresholds 2 (non-complementary) and 4 (complementary) across all 91 pairs (compressed_threshold), and common multiplier ideal 4 Z (common_multiplier_iff, all_91_four).
Cl40_08_ExactIndex.lean	Exact lattice index in so(14): Reduces the 8-generator span InLieSpan8 to InLieSpan5 (eight_iff_five, eight_iff_paired) and builds an explicit bijection between CompressedQuotient and Fin (2 ^ 50) (cl40_exact_index, decimal 1125899906842624).
Ниже — часть 2 из 2 (вставляется сразу после таблицы раздела 1).
README.md — часть 2 из 2

2. General Even Dimension N = 2m (m >= 2), Sandwich Bound & Group Law


Module File	Mathematical Focus & Formalized Result
EvenIntegralLattice.lean
	General 4 * A skew-matrix sandwich: Proves inLieSpan_isSkew, elemF_comm_adj, inLieSpan_four_chain, skew_eq_sum_upperPair, and sandwich_four_skew: if gen consists of skew matrices and generates 4 * elemF u v for all Nat.lt u.val v.val, then every skew matrix A satisfies 4 * A in InLieSpan gen.
EvenClifford_01a_SumBase.lean
	Parametric base (N = 2m): Division-free relation 2 * (Gamma_a * Gamma_b) = [Gamma_a, Gamma_b], paired rotation bracket identities, reflection-parity and mod-4 trace invariant InLatticeInv, sharp 4 * K_x vs 2 * K_0 bounds, 16-dimensional Cl(4, 0) realization (m = 8), and star spanning-tree equivalence inGeneratedLattice_iff_starSpanning.
EvenClifford_05_ExactQuotient.lean
	Exact quotient & bit syndromes: Global equivalence inGeneratedLattice_iff_inLatticeInv, four_skew_in_generated, canonical bit-syndrome encoding BitSyndrome m / packBitSyndrome m of length quotientIndexLog2 m = m * m + 1 (50 at m = 7), and canonical representatives repMatrix m.
EvenClifford_06_Bridge.lean
	Unified bridge certificate: Three-way equivalence StarSpanningLattice m <-> InGeneratedLattice m <-> InLatticeInv m (lattice_three_way_iff), coset classification via packBitSyndrome, dimension separation (m = 4 -> 17, m = 7 -> 50, m = 8 -> 65), and one-way inclusion of cl40LieGens on Z^16 into StarSpanningLattice 8.
EvenClifford_07_ExactIndex.lean
	Exact finite ranking: Explicit bijections (rank, unrank, rank_eq_iff, pairedBitsBijection, paired_exact_index) between the additive quotient of skew-symmetric integer matrices modulo InGeneratedLattice m and Fin (2 ^ (m * m + 1)).
EvenClifford_08_GroupLawAndHigher.lean
	Quotient group law & higher even n >= 4: Carry-coupled addition syndromeAdd (decodeBitSyndrome_matAdd), element of order 4 (unitAnti0_order_four), higher-dimension bounds higher_even_four_skew and higher_even_pair_threshold for 2 * halfDimEven n = 2 ^ n - 2, and additive projection phiZ4 onto Z / 4Z (phiZ4_add_of_tail_even).
EvenClifford_11a_TailCarry.lean
	Tail carry & mod-4 cocycle: Multiplication-free parity and carry helpers (parityNat, parityBool, bitCarryMod4, parityFin4), exact lift identity parityNat_add_lift, 2-cocycle associativity law bitCarryMod4_cocycle_mod4, and negation identity bitCarryMod4_neg_self.

2. General Even Dimension N = 2m (m >= 2), Sandwich Bound & Group LawЭкспортировать в Таблицы

3. Odd-n Block Centralizer Classification (n >= 3)


Module File	Mathematical Focus & Formalized Result
CliffordOdd_Blocks-v7.lean
	Odd-n block Lie algebras: Sign classification volumeEps n = 1 (n = 3 mod 4, so(m) + so(m)) and volumeEps n = -1 (n = 1 mod 4, su(m)), dimension formula oddLieDimChecked (n = 3 -> 6, n = 5 -> 224, n = 7 -> 3906), dyadic Lie closure characterization inDyadicLie_iff_isAdmissibleBlock, and explicit basis indexing (listingEpsNegOne).

3. Odd-n Block Centralizer Classification (n >= 3)Экспортировать в Таблицы

Key Theorem Signatures

lean
theorem Cl40ExactIndex.cl40_exact_index :
    HasSize CompressedQuotient (2 ^ 50)

theorem Bridge14.compressed_threshold (x y : Fin 14) (hxy : x ≠ y) (d : Int) :
    InLieSpan5 (IntegralLatticeCl40.matSmul d (IntegralLatticeCl40.F x y)) ↔
      (if x.val + y.val = 13 then (4 : Int) else 2) ∣ d

theorem EvenIntegralLattice.sandwich_four_skew {N : Nat} {gen : IMat N → Prop}
    (hgen : ∀ B, gen B → IsSkew B)
    (h4 : ∀ u v : Fin N, Nat.lt u.val v.val → InLieSpan gen (matScale 4 (elemF u v))) :
    (∀ A : IMat N, IsSkew A → InLieSpan gen (matScale 4 A)) ∧
    (∀ B : IMat N, InLieSpan gen B → IsSkew B)

theorem CliffordOddStep20b2.inDyadicLie_iff_isAdmissibleBlock {m : Nat} {ε : Int}
    (hε : ε = 1 ∨ ε = -1)
    {gen : BlockHD m → Prop}
    (hgen : ∀ x, gen x → IsAdmissibleBlock ε x)
    (hskew : ∀ a b : Fin m, Nat.lt a.val b.val →
      InDyadicLie ε gen (upperBlock (CliffordOdd.elemSkew a b)))
    {v w : Fin m} (hvw : v ≠ w)
    (hseed : InDyadicLie ε gen (lowerBlock (elemD ε v w)))
    (x : BlockHD m) :
    InDyadicLie ε gen x ↔ IsAdmissibleBlock ε x
Используйте код с осторожностью.

Mathematical Scope

• Compressed Cl(n, 0) Representations and Lie Closure:
	• Action of the 2n left and right Clifford multiplication operators on the (2^n - 2)-dimensional subspace of non-trivial basis words (quotienting out the scalar 1 and pseudoscalar omega).
	• Exact integer identity connecting the even Clifford subalgebra Cl^0(n, 0) and matrix commutators without division by 2: 2 * (Gamma_a * Gamma_b) = [Gamma_a, Gamma_b].
• Integral Lie Lattices, Multipliers, and Quotient Structure over Z:
	• Paired elementary rotations H_s(x, y) = F(x, y) + s * F(comp x, comp y) (s in {+1, -1}) reduce to a star around vertex 0 for all m >= 2.
	• Sharp coordinate thresholds: 2 * F(x, y) for non-complementary pairs (y != comp x) and 4 * F(x, comp x) for complementary pairs across all even n >= 4.
	• Exact additive quotient index 2 ^ (m * m + 1) (2 ^ 50 = 1125899906842624 for Cl(4, 0) in so(14), m = 7) with carry extension of exponent 4 (unitAnti0_order_four).
• Odd-n Block Centralizer Decomposition (n >= 3):
	• Block matrices X(H, D) = [[H, eps * D], [D, H]] commuting with J = [[0, eps * I_m], [I_m, 0]] (J^2 = eps * I_{2m}) decompose via (H + D, H - D) for eps = 1 (n = 3 mod 4) and H + i * D with tr(D) = 0 for eps = -1 (n = 1 mod 4).

Local Build & Automated Verification

Every push and pull request to main or master runs the Build & Check Zero-Sorry workflow (.github/workflows/lean.yml), which downloads Lean 4, rejects any sorry or custom axiom, resolves import dependencies recursively into build/*.olean, and writes a verification summary to the GitHub Actions job summary.
To run the exact same check locally:
bash
mkdir -p build

build_module() {
  local mod="$1"
  local src="${mod}.lean"
  local out="build/${mod}.olean"

  [ -f "$src" ] || return 0
  [ -f "$out" ] && return 0

  for dep in $(grep -E '^[[:space:]]*import[[:space:]]+' "$src" | awk '{print $2}'); do
    build_module "$dep"
  done

  echo "Verifying $src..."
  LEAN_PATH=build lean -o "$out" "$src"
}

for file in $(find . -maxdepth 1 -name "*.lean" | sed 's|^\./||' | sort); do
  build_module "${file%.lean}"
done

