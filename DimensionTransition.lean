import Z4Transition

/-!
  # Dimension-4 Phase Transition in Compressed Twisted Group Algebras over 𝔽₂ⁿ

  Formalization in pure Lean 4 (`Init`, zero `Mathlib`, zero `sorry`).

  ## Summary of Results
  We study the compressed left and right multiplication operators `compressedL F a` and
  `compressedR F b` of a 2-cochain-twisted group algebra `K^F[ℤ₂ⁿ]` restricted to the
  punctured hypercube `W_n = {1, ..., 2ⁿ - 2}` (removing the scalar `0` and pseudoscalar `ω = 2ⁿ - 1`).

  1. **Three-Valued Phase-Absorption Monoid (`PhaseAction`, `ℤ₂⁰`)**:
     Boundary absorption on `{0, ω}` together with sign flips `{±1}` is modeled by the
     three-element involutive monoid with zero `{zero, one, absorb}` (`ℤ₂ ∪ {0}`), matching
     the matrix entries of `compressedL` and `compressedR`.
  2. **Dimensional Dichotomy via the Fano Plane `PG(2, 2)`**:
     - For `n = 3` (`dim W_3 = 6`), no 7-point `XOR`-closed configuration (`PG(2, 2)`) embeds
       into `W_3` (`no_fano_in_W3`), forcing boundary absorption on every triple.
     - For `n ≥ 4` (`dim W_n ≥ 14`), the lower 3-bit subcube `{1, ..., 7}` embeds cleanly
       into `W_n` without hitting `{0, ω}` (`fanoEmbeddingGe4`).
  3. **Associative Interior Commutativity (`associative_interior_comm`)**:
     When the 3-coboundary `∂F` is trivial (`coboundary3 F = 1`), compressed left and right
     shifts commute on all interior states away from `{0, ω}`.
  4. **Non-Associative Escape from `so(2ⁿ - 2)` (`nonassociative_escape_so`)**:
     For `n ≥ 4` and the cubic 2-cochain `D_{0,1,2}`, the nested commutator
     `C₂ = [[L₀, R₂], L₁]` yields a nonzero symmetric component `S₂ = C₂ + C₂ᵀ` with
     `S₂(u, v) = 6`, escaping the orthogonal Lie algebra `so(2ⁿ - 2)` into `gl(2ⁿ - 2)`
     and `u(2ⁿ - 2, ℤ[i])`.

  Built directly upon `CliffordOdd.Z4Transition` without redundant definitions.
-/

namespace CliffordOdd.PhaseTransition

open CliffordOdd.Z4Transition

/-! ### 1. Three-Valued Phase-Absorption Carrier (`ℤ₂⁰ = {0, 1, ⊥}`) -/

/-- Three-valued phase-absorption carrier representing signed transitions and boundary absorption:
    - `zero`   : unflipped phase (`+1`);
    - `one`    : inverted phase (`-1`);
    - `absorb` : boundary absorption at the poles `{0, ω}` (`0`). -/
inductive PhaseAction where
  | zero   : PhaseAction
  | one    : PhaseAction
  | absorb : PhaseAction
  deriving DecidableEq, Repr

/-- Phase inversion on `ℤ₂⁰`: swaps `zero ↔ one` while fixing the absorbing element `absorb`. -/
def PhaseAction.invert : PhaseAction → PhaseAction
  | .zero   => .one
  | .one    => .zero
  | .absorb => .absorb

/-- Involution property of `PhaseAction.invert`. -/
theorem PhaseAction.invert_invert (x : PhaseAction) : x.invert.invert = x := by
  cases x <;> rfl

/-- Representation homomorphism `ℤ₂⁰ → {+1, -1, 0} ⊂ ℤ`. -/
def PhaseAction.toSign : PhaseAction → Int
  | .zero   => 1
  | .one    => -1
  | .absorb => 0

/-- Compatibility of phase inversion with integer sign negation. -/
theorem PhaseAction.toSign_invert (x : PhaseAction) : x.invert.toSign = - x.toSign := by
  cases x <;> rfl

/-! ### 2. Boundary Absorption and Compressed Shift Operators on `W_n` -/

/-- Characteristic predicate for the boundary poles `{0, ω}` of the `n`-cube (`ω = 2ⁿ - 1`). -/
def isBoundaryPole (n : Nat) (x : CubeIdx n) : Bool :=
  !inWorkMask x

/-- Three-valued action of the left generator `e_a` on an interior state `j ∈ W_n`:
    yields `.absorb` if `e_a ⊕ j ∈ {0, ω}`, and `.zero` / `.one` according to `F(e_a, j)`. -/
def leftPhaseAction {n : Nat} (F : SignCochain n) (a : Fin n) (j : WorkIdx n) : PhaseAction :=
  let target := xorIdx (genIdx a) (embedWork j)
  if !inWorkMask target then
    .absorb
  else if F (genIdx a) (embedWork j) = 1 then
    .zero
  else
    .one

/-- Three-valued action of the right generator `e_b` on an interior state `j ∈ W_n`. -/
def rightPhaseAction {n : Nat} (F : SignCochain n) (b : Fin n) (j : WorkIdx n) : PhaseAction :=
  let target := xorIdx (embedWork j) (genIdx b)
  if !inWorkMask target then
    .absorb
  else if F (embedWork j) (genIdx b) = 1 then
    .zero
  else
    .one

/-- Matrix entries of `compressedL F a` coincide with `leftPhaseAction F a`. -/
theorem compressedL_eq_leftPhaseAction {n : Nat} {F : SignCochain n} (hF : IsValidCochain F)
    (a : Fin n) (i j : WorkIdx n) :
    compressedL F a i j =
      if xorIdx (genIdx a) (embedWork j) = embedWork i then
        (leftPhaseAction F a j).toSign
      else
        0 := by
  dsimp only [compressedL, monomialShift, leftPhaseAction]
  by_cases htarget : xorIdx (genIdx a) (embedWork j) = embedWork i
  · rw [ite_eq_left htarget, ite_eq_left htarget]
    have hmask : inWorkMask (xorIdx (genIdx a) (embedWork j)) = true := by
      rw [htarget]; exact inWorkMask_embedWork i
    rw [hmask, Bool.not_true, ite_eq_right (by decide)]
    rcases hF.1 (genIdx a) (embedWork j) with h1 | hm1
    · rw [ite_eq_left h1, h1]; rfl
    · rw [ite_eq_right (by omega), hm1]; rfl
  · rw [ite_eq_right htarget, ite_eq_right htarget]

/-- Matrix entries of `compressedR F b` coincide with `rightPhaseAction F b`. -/
theorem compressedR_eq_rightPhaseAction {n : Nat} {F : SignCochain n} (hF : IsValidCochain F)
    (b : Fin n) (i j : WorkIdx n) :
    compressedR F b i j =
      if xorIdx (embedWork j) (genIdx b) = embedWork i then
        (rightPhaseAction F b j).toSign
      else
        0 := by
  dsimp only [compressedR, monomialShift, rightPhaseAction]
  by_cases htarget : xorIdx (embedWork j) (genIdx b) = embedWork i
  · rw [ite_eq_left htarget, ite_eq_left htarget]
    have hmask : inWorkMask (xorIdx (embedWork j) (genIdx b)) = true := by
      rw [htarget]; exact inWorkMask_embedWork i
    rw [hmask, Bool.not_true, ite_eq_right (by decide)]
    rcases hF.1 (embedWork j) (genIdx b) with h1 | hm1
    · rw [ite_eq_left h1, h1]; rfl
    · rw [ite_eq_right (by omega), hm1]; rfl
  · rw [ite_eq_right htarget, ite_eq_right htarget]

/-- Boundary absorption lemma: whenever `e_a ⊕ j` hits `{0, ω}`, `leftPhaseAction` evaluates
    to `.absorb` and the `j`-th column of `compressedL F a` vanishes identically. -/
theorem leftPhaseAction_absorb_on_pole {n : Nat} (F : SignCochain n) (a : Fin n) (j : WorkIdx n)
    (hpole : isBoundaryPole n (xorIdx (genIdx a) (embedWork j)) = true) :
    leftPhaseAction F a j = .absorb ∧ ∀ i : WorkIdx n, compressedL F a i j = 0 := by
  dsimp only [isBoundaryPole] at hpole
  refine ⟨?_, ?_⟩
  · dsimp only [leftPhaseAction]
    rw [ite_eq_left hpole]
  · intro i
    dsimp only [compressedL, monomialShift]
    have hne : xorIdx (genIdx a) (embedWork j) ≠ embedWork i := by
      intro heq
      have hm := inWorkMask_embedWork i
      rw [← heq] at hm
      rw [hm] at hpole
      contradiction
    rw [ite_eq_right hne]

/-! ### 3. Projective Fano Plane `PG(2, 2)` Obstruction and Embedding in `W_n` -/

/-- Combinatorial embedding of the Fano plane `PG(2, 2)` into the punctured hypercube `W_n`:
    7 pairwise distinct interior vertices closed under bitwise `XOR`. -/
structure FanoEmbedding (n : Nat) where
  pt : Fin 7 → WorkIdx n
  inj : ∀ i j : Fin 7, pt i = pt j → i = j
  xor_closed : ∀ i j : Fin 7, i ≠ j →
    ∃ k : Fin 7, xorIdx (embedWork (pt i)) (embedWork (pt j)) = embedWork (pt k)

/-- **Obstruction at `n = 3`**:
    Because `dim W_3 = 2³ - 2 = 6 < 7`, no 7-point `XOR`-closed configuration `PG(2, 2)` can be
    realized inside `W_3` without hitting the boundary poles `{0, ω}`. -/
theorem no_fano_in_W3 : IsEmpty (FanoEmbedding 3) := by
  refine ⟨fun f => ?_⟩
  have hlt : ∀ i : Fin 7, (f.pt i).val < 6 := fun i => (f.pt i).isLt
  have hne : ∀ i j : Fin 7, i ≠ j → (f.pt i).val ≠ (f.pt j).val :=
    fun i j hij hv => hij (f.inj i j (Fin.ext hv))
  have h01 := hne 0 1 (by decide); have h02 := hne 0 2 (by decide); have h03 := hne 0 3 (by decide)
  have h04 := hne 0 4 (by decide); have h05 := hne 0 5 (by decide); have h06 := hne 0 6 (by decide)
  have h12 := hne 1 2 (by decide); have h13 := hne 1 3 (by decide); have h14 := hne 1 4 (by decide)
  have h15 := hne 1 5 (by decide); have h16 := hne 1 6 (by decide); have h23 := hne 2 3 (by decide)
  have h24 := hne 2 4 (by decide); have h25 := hne 2 5 (by decide); have h26 := hne 2 6 (by decide)
  have h34 := hne 3 4 (by decide); have h35 := hne 3 5 (by decide); have h36 := hne 3 6 (by decide)
  have h45 := hne 4 5 (by decide); have h46 := hne 4 6 (by decide); have h56 := hne 5 6 (by decide)
  have v0 := hlt 0; have v1 := hlt 1; have v2 := hlt 2; have v3 := hlt 3
  have v4 := hlt 4; have v5 := hlt 5; have v6 := hlt 6
  omega

/-- **Unobstructed Embedding for `n ≥ 4`**:
    For `n ≥ 4` (`dim W_n ≥ 14`), the lower 3-bit subcube `{1, ..., 7}` (`WorkIdx` `0..6`)
    embeds `PG(2, 2)` into `W_n` strictly away from `{0, ω}`. -/
def fanoEmbeddingGe4 (n : Nat) (hn : 4 ≤ n) : FanoEmbedding n where
  pt i := ⟨i.val, by
    have h16 : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
    dsimp [workDim]; omega⟩
  inj i j h := Fin.ext (congrArg Fin.val h)
  xor_closed i j hij := by
    have h16 : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
    have hxor_pos : 0 < (i.val + 1) ^^^ (j.val + 1) := by
      intro h0
      have h0' : (i.val + 1) ^^^ (j.val + 1) = 0 := Nat.eq_zero_of_not_pos h0
      have heq : i.val + 1 = j.val + 1 := Nat.xor_eq_zero.mp h0'
      exact hij (Fin.ext (by omega))
    have hxor_lt8 : (i.val + 1) ^^^ (j.val + 1) < 8 := by
      have hi8 : i.val + 1 < 8 := by omega
      have hj8 : j.val + 1 < 8 := by omega
      exact Nat.xor_lt_two_pow (n := 3) hi8 hj8
    refine ⟨⟨((i.val + 1) ^^^ (j.val + 1)) - 1, by omega⟩, ?_⟩
    apply Fin.ext
    dsimp [xorIdx, embedWork]
    omega

/-! ### 4. Associative Limit and Non-Associative Escape from `so(2ⁿ - 2)` -/

/-- **Interior Commutativity in the Associative Limit (`∂F ≡ 1`)**:
    When the 3-coboundary `coboundary3 F` vanishes identically (`= 1`), compressed left and right
    shift operators commute on all interior states whose shifted images remain inside `W_n`. -/
theorem associative_interior_comm {n : Nat} {F : SignCochain n} (hF : IsValidCochain F)
    (htriv : ∀ x y z : CubeIdx n, coboundary3 F x y z = 1)
    (a b : Fin n) (i j : WorkIdx n)
    (hL : inWorkMask (xorIdx (genIdx a) (embedWork j)) = true)
    (hR : inWorkMask (xorIdx (embedWork j) (genIdx b)) = true) :
    matComm (compressedL F a) (compressedR F b) i j = 0 := by
  rw [matComm_LR_interior_entry hF a b i j hL hR,
      htriv (genIdx a) (embedWork j) (genIdx b), Int.sub_self, Int.mul_zero]
  split <;> rfl

/-- Summary specification of the dimension-4 transition for compressed `ℤ₂ⁿ`-twisted operators. -/
structure DimensionTransitionSpec (n : Nat) : Prop where
  /-- 1. Involutive structure of the three-valued phase-absorption carrier `ℤ₂⁰`. -/
  phase_involution : ∀ x : PhaseAction, x.invert.invert = x
  /-- 2. Projective obstruction to `PG(2, 2)` in `W_3`. -/
  fano_obstructed_at_three : n = 3 → IsEmpty (FanoEmbedding n)
  /-- 3. Unobstructed `PG(2, 2)` embedding in `W_n` for all `n ≥ 4`. -/
  fano_unobstructed_ge_four : 4 ≤ n → Nonempty (FanoEmbedding n)
  /-- 4. Interior commutativity of `compressedL` and `compressedR` when `∂F ≡ 1`. -/
  associative_limit_comm : ∀ (F : SignCochain n), IsValidCochain F →
    (∀ x y z : CubeIdx n, coboundary3 F x y z = 1) →
    ∀ (a b : Fin n) (i j : WorkIdx n),
      inWorkMask (xorIdx (genIdx a) (embedWork j)) = true →
      inWorkMask (xorIdx (embedWork j) (genIdx b)) = true →
      matComm (compressedL F a) (compressedR F b) i j = 0
  /-- 5. Non-associative escape from `so(2ⁿ - 2)` for `n ≥ 4`:
      under the cubic 2-cochain `F = D_{0,1,2}`, the nested commutator
      `C₂ = [[L₀, R₂], L₁]` has nonzero symmetric part `S₂ = C₂ + C₂ᵀ` (`S₂(u, v) = 6`),
      yielding `Tr(S₂²) > 0` in `gl(2ⁿ - 2)` and a skew-Hermitian element
      `i • S₂² ∈ u(2ⁿ - 2, ℤ[i])` with strictly positive imaginary trace. -/
  nonassociative_escape_so : 4 ≤ n →
    let e0 : Fin n := ⟨0, by omega⟩
    let e1 : Fin n := ⟨1, by omega⟩
    let e2 : Fin n := ⟨2, by omega⟩
    let F := cubicCochain e0 e1 e2
    let C2 := matComm (matComm (compressedL F e0) (compressedR F e2)) (compressedL F e1)
    let S2 : WorkMat n := fun p q => symDefect C2 p q
    (∃ u v : WorkIdx n, S2 u v = 6 ∧ ¬ IsSkewSym C2) ∧
    0 < workTrace (matMul S2 S2) ∧
    IsSkewHermitian (smulI (matMul S2 S2)) ∧
    0 < (cworkTrace (smulI (matMul S2 S2))).im

/-- **Main Theorem (`dimension_four_phase_transition`)**:
    Establishes the four-part structural transition between `n = 3` and `n ≥ 4`
    for compressed `ℤ₂ⁿ`-twisted shift operators on `W_n` in pure Lean 4 (`Init`). -/
theorem dimension_four_phase_transition (n : Nat) (_hn : 3 ≤ n) :
    DimensionTransitionSpec n where
  phase_involution := PhaseAction.invert_invert
  fano_obstructed_at_three h3 := h3 ▸ no_fano_in_W3
  fano_unobstructed_ge_four hn4 := ⟨fanoEmbeddingGe4 n hn4⟩
  associative_limit_comm _ hF htriv a b i j hL hR := associative_interior_comm hF htriv a b i j hL hR
  nonassociative_escape_so hn4 := by
    intro e0 e1 e2 F C2 S2
    have hpow : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn4
    let u : WorkIdx n := ⟨2, by dsimp [workDim]; omega⟩
    let v : WorkIdx n := ⟨3, by dsimp [workDim]; omega⟩
    have h_def_skew := cubicCochain_symDefect_and_escapes_so n hn4
    have h_sym_S2 : ∀ i j : WorkIdx n, S2 j i = S2 i j :=
      fun i j => Int.add_comm (C2 j i) (C2 i j)
    have h_tr_pos : 0 < workTrace (matMul S2 S2) :=
      workTrace_sym_sq_pos h_sym_S2 (u := u) (v := v) (by
        have h6 : S2 u v = 6 := h_def_skew.1
        rw [h6]; decide)
    have h_unitary := smulI_sq_in_u_and_nonzero_im_trace h_sym_S2 h_tr_pos
    exact ⟨⟨u, v, h_def_skew.1, h_def_skew.2⟩, h_tr_pos, h_unitary.1, h_unitary.2⟩

end CliffordOdd.PhaseTransition

#print axioms CliffordOdd.PhaseTransition.dimension_four_phase_transition
