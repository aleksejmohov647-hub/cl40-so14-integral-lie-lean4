import EvenClifford_10_GroupIso

/-!
# EvenClifford_12_Z4Bridge

Standalone Lean 4 (`Init` only, zero Mathlib, zero `sorry`, zero custom axioms)
arithmetic bridge aligning `(matrixToModel m hm X).z4` with mod-4 residue classes
and `z4Invariant m X` via `tailAntiParitySum m X`.
-/

namespace EvenClifford12Z4Bridge

open EvenClifford01a
open EvenClifford05ExactQuotient
open EvenClifford08GroupLawAndHigher
open EvenClifford10GroupIso

/-- Arithmetic packing of a parity bit `a0 ∈ {0, 1}` and carry bit `t ∈ {0, 1}`
    into `Fin 4`, matching the `z4` field of `syndromeToModel`. -/
def packZ4 (a0 t : Bool) : Fin 4 :=
  ⟨(b2n a0 + 2 * b2n t) % 4, Nat.mod_lt _ (by omega)⟩

/-- `packZ4` agrees definitionally with the `z4` coordinate of `syndromeToModel`. -/
theorem syndromeToModel_z4_eq_packZ4 (m : Nat) (hm : 1 ≤ m) (b : BitSyndrome m) :
    (syndromeToModel m hm b).z4 = packZ4 (b.antiBit ⟨0, by omega⟩) b.tauBit :=
  rfl

/-- Values of `packZ4` match `b2n a0 + 2 * b2n t` without wraparound modulo `4`. -/
theorem packZ4_val (a0 t : Bool) :
    (packZ4 a0 t).val = b2n a0 + 2 * b2n t := by
  cases a0 <;> cases t <;> decide

/-- Exact bit recovery from `packZ4`, matching `modelToSyndrome`. -/
theorem packZ4_unpack (a0 t : Bool) :
    decide ((packZ4 a0 t).val % 2 = 1) = a0 ∧
    decide (2 ≤ (packZ4 a0 t).val) = t := by
  cases a0 <;> cases t <;> decide

/-- Criterion identifying `packZ4 a0 t` with the nonnegative mod-4 residue of `z : Int`. -/
theorem packZ4_eq_intMod4 (a0 t : Bool) (z : Int)
    (hz : z % 4 = ((b2n a0 + 2 * b2n t : Nat) : Int)) :
    packZ4 a0 t =
      ⟨(z % 4).toNat, by
        have _hge : 0 ≤ z % 4 := Int.emod_nonneg _ (by omega)
        have _hlt : z % 4 < 4 := Int.emod_lt_of_pos _ (by omega)
        omega⟩ := by
  apply Fin.ext
  dsimp only
  rw [packZ4_val, hz]
  cases a0 <;> cases t <;> decide

/-- Left inverse of `packZ4_unpack`: every `x : Fin 4` is recovered from its two bits. -/
theorem packZ4_of_bits (x : Fin 4) :
    packZ4 (decide (x.val % 2 = 1)) (decide (2 ≤ x.val)) = x := by
  have hbits :
      b2n (decide (0 % 2 = 1)) + 2 * b2n (decide (2 ≤ 0)) = 0 ∧
      b2n (decide (1 % 2 = 1)) + 2 * b2n (decide (2 ≤ 1)) = 1 ∧
      b2n (decide (2 % 2 = 1)) + 2 * b2n (decide (2 ≤ 2)) = 2 ∧
      b2n (decide (3 % 2 = 1)) + 2 * b2n (decide (2 ≤ 3)) = 3 := by
    decide
  rcases x with ⟨v, hv⟩
  apply Fin.ext
  rw [packZ4_val]
  dsimp only
  match v, hv with
  | 0, _ => exact hbits.1
  | 1, _ => exact hbits.2.1
  | 2, _ => exact hbits.2.2.1
  | 3, _ => exact hbits.2.2.2
  | v + 4, hv => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 4 v) hv)

/-- Splitting `antiParitySum m X` into the `k = 0` term and `tailAntiParitySum m X`. -/
theorem antiParitySum_eq_head_add_tail (m : Nat) (hm : 1 ≤ m) (X : Mat (2 * m)) :
    antiParitySum m X =
      X ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩ % 2 + tailAntiParitySum m X := by
  unfold antiParitySum tailAntiParitySum
  let fFull : Nat → Int := fun k =>
    if _hk : k < m then
      X ⟨k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩ % 2
    else 0
  let fTail : Nat → Int := fun k =>
    if _hk : 1 ≤ k ∧ k < m then
      X ⟨k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩ % 2
    else 0
  change sumNat m fFull =
    X ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩ % 2 + sumNat m fTail
  have hstep : ∀ t : Nat, t + 1 ≤ m →
      sumNat (t + 1) fFull =
        X ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩ % 2 + sumNat (t + 1) fTail := by
    intro t ht
    induction t with
    | zero =>
      have h0m : 0 < m := by omega
      have hnot : ¬ (1 ≤ 0 ∧ 0 < m) := by omega
      have hf0 : fFull 0 = X ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩ % 2 := by
        dsimp only [fFull]
        rw [dite_eq_left h0m]
        have hj :
            (⟨2 * m - 1 - 0, by omega⟩ : Fin (2 * m)) = ⟨2 * m - 1, by omega⟩ :=
          Fin.ext (Nat.sub_zero (2 * m - 1))
        rw [hj]
      have ht0 : fTail 0 = 0 := by
        dsimp only [fTail]
        rw [dite_eq_right hnot]
      simp only [sumNat, hf0, ht0]
      omega
       | succ s ih =>
      have hsm : s + 1 < m := by omega
      have hcond : 1 ≤ s + 1 ∧ s + 1 < m := by omega
      have hsame : fFull (s + 1) = fTail (s + 1) := by
        dsimp only [fFull, fTail]
        rw [dite_eq_left hsm, dite_eq_left hcond]
      change sumNat (s + 1) fFull + fFull (s + 1) =
        X ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩ % 2 +
          (sumNat (s + 1) fTail + fTail (s + 1))
      rw [ih (Nat.le_of_succ_le ht), hsame]
      omega
  have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have hres := hstep (m - 1) (by omega)
  rwa [congrArg (fun n => sumNat n fFull) hm_eq,
       congrArg (fun n => sumNat n fTail) hm_eq] at hres

private theorem mod4_of_split (tau full head tail : Int) (t : Bool)
    (hsplit : full = head + tail)
    (hhead : head = 0 ∨ head = 1)
    (ht : (t = false ∧ (tau - full) % 4 = 0) ∨
          (t = true ∧ (tau - full) % 4 = 2)) :
    (tau - tail) % 4 = head + (2 : Int) * boolToInt t := by
  have hf : boolToInt false = 0 := rfl
  have htr : boolToInt true = 1 := rfl
  rcases hhead with hh | hh <;> rcases ht with ⟨htb, hmod⟩ | ⟨htb, hmod⟩
  · rw [hsplit, hh] at hmod; rw [hh, htb, hf]; omega
  · rw [hsplit, hh] at hmod; rw [hh, htb, htr]; omega
  · rw [hsplit, hh] at hmod; rw [hh, htb, hf]; omega
  · rw [hsplit, hh] at hmod; rw [hh, htb, htr]; omega

/-- Exact equality between `(matrixToModel m hm X).z4` and `z4Invariant m X`
    for all `1 ≤ m` (including odd tails). -/
theorem matrixToModel_z4_eq_z4Invariant (m : Nat) (hm : 1 ≤ m) (X : Mat (2 * m)) :
    (matrixToModel m hm X).z4 = z4Invariant m X := by
  have hm0 : 0 < m := by omega
  unfold matrixToModel
  rw [syndromeToModel_z4_eq_packZ4 m hm (decodeBitSyndrome m X)]
  dsimp only [z4Invariant]
  apply packZ4_eq_intMod4
  have hb : ∀ b : Bool, (b2n b : Int) = boolToInt b := fun b => by cases b <;> rfl
  have h2 : ((2 : Nat) : Int) = (2 : Int) := rfl
  rw [Int.natCast_add, Int.natCast_mul, h2, hb, hb]
  have hhead_eq :
      boolToInt ((decodeBitSyndrome m X).antiBit ⟨0, hm0⟩) =
        X ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩ % 2 := by
    dsimp only [decodeBitSyndrome]
    rw [boolToInt_isOddInt]
    exact congrArg (fun j : Fin (2 * m) => X ⟨0, by omega⟩ j % 2)
      (Fin.ext (Nat.sub_zero (2 * m - 1)))
  rw [hhead_eq]
  refine mod4_of_split (tauM m X) (antiParitySum m X)
    (X ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩ % 2)
    (tailAntiParitySum m X) (decodeBitSyndrome m X).tauBit
    (antiParitySum_eq_head_add_tail m hm X) ?_ ?_
  · have := Int.emod_nonneg (X ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩) (by omega : (2 : Int) ≠ 0)
    have := Int.emod_lt_of_pos (X ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩) (by omega : (0 : Int) < 2)
    omega
  · dsimp only [decodeBitSyndrome]
    rw [ite_eq_left hm0]
    rcases tauM_sub_antiParitySum_mod4 m X with h0 | h2m
    · exact Or.inl ⟨beq_eq_false_iff_ne.mpr (by omega), h0⟩
    · exact Or.inr ⟨beq_iff_eq.mpr h2m, h2m⟩

/-- Linear projection `X ↦ tauM m X mod 4` into `Fin 4`, free of `tailAntiCarry`. -/
def tauMod4Hom (m : Nat) (X : Mat (2 * m)) : Fin 4 :=
  ⟨(tauM m X % 4).toNat, by
    have _hge : 0 ≤ tauM m X % 4 := Int.emod_nonneg (tauM m X) (by omega)
    have _hlt : tauM m X % 4 < 4 := Int.emod_lt_of_pos (tauM m X) (by omega)
    omega⟩

/-- Unconditional additivity of `tauMod4Hom` under `matAdd`. -/
theorem tauMod4Hom_matAdd (m : Nat) (X Y : Mat (2 * m)) :
    tauMod4Hom m (matAdd X Y) = addFin4 (tauMod4Hom m X) (tauMod4Hom m Y) := by
  have htau := tauM_add m X Y
  have hX : ((tauM m X % 4).toNat : Int) = tauM m X % 4 :=
    Int.toNat_of_nonneg (Int.emod_nonneg (tauM m X) (by omega))
  have hY : ((tauM m Y % 4).toNat : Int) = tauM m Y % 4 :=
    Int.toNat_of_nonneg (Int.emod_nonneg (tauM m Y) (by omega))
  have hXY : ((tauM m (matAdd X Y) % 4).toNat : Int) = tauM m (matAdd X Y) % 4 :=
    Int.toNat_of_nonneg (Int.emod_nonneg (tauM m (matAdd X Y)) (by omega))
  apply Fin.ext
  apply Int.ofNat.inj
  change ((tauM m (matAdd X Y) % 4).toNat : Int) =
    ((((tauM m X % 4).toNat + (tauM m Y % 4).toNat) % 4 : Nat) : Int)
  omega

/-- Defect-free additive map into `AbelianModel m` replacing `z4` with `tauMod4Hom`. -/
def groupHomModel (m : Nat) (hm : 1 ≤ m) (X : Mat (2 * m)) : AbelianModel m :=
  { matrixToModel m hm X with z4 := tauMod4Hom m X }

/-- `groupHomModel` preserves `IsCanonicalModel` on all unused `Z / 2Z` slots. -/
theorem groupHomModel_isCanonical (m : Nat) (hm : 1 ≤ m) (X : Mat (2 * m)) :
    IsCanonicalModel m (groupHomModel m hm X) :=
  matrixToModel_isCanonical m hm X

/-- Unconditional group homomorphism law on all coordinates (`z4` and all `Z / 2Z` slots). -/
theorem groupHomModel_matAdd (m : Nat) (hm : 1 ≤ m) (X Y : Mat (2 * m)) :
    groupHomModel m hm (matAdd X Y) =
      AbelianModel.add (groupHomModel m hm X) (groupHomModel m hm Y) := by
  obtain ⟨hU, hC, hA⟩ := matrixToModel_z2_add m hm X Y
  dsimp only [groupHomModel, AbelianModel.add]
  congr 1
  · exact tauMod4Hom_matAdd m X Y
  · funext u v; exact hU u v
  · funext u v; exact hC u v
  · funext u; exact hA u

private theorem antiParitySum_mod2_eq_tauM_mod2 (m : Nat) (X : Mat (2 * m)) :
    antiParitySum m X % 2 = tauM m X % 2 := by
  unfold antiParitySum tauM
  let f : Nat → Int := fun k =>
    if _hk : k < m then X ⟨k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩ % 2 else 0
  let g : Nat → Int := fun u =>
    if hu : u < 2 * m then X ⟨u, hu⟩ ⟨2 * m - 1 - u, by omega⟩ else 0
  change sumNat m f % 2 = sumNat m g % 2
  have hstep : ∀ r, r ≤ m → sumNat r f % 2 = sumNat r g % 2 := by
    intro r hr
    induction r with
    | zero => rfl
    | succ n ih =>
      have hn : n < m := by omega
      have hn2 : n < 2 * m := by omega
      have hp := ih (by omega)
      have hf : f n = X ⟨n, by omega⟩ ⟨2 * m - 1 - n, by omega⟩ % 2 := by
        dsimp only [f]; exact dite_eq_left hn
      have hg : g n = X ⟨n, hn2⟩ ⟨2 * m - 1 - n, by omega⟩ := by
        dsimp only [g]; exact dite_eq_left hn2
      change (sumNat n f + f n) % 2 = (sumNat n g + g n) % 2
      rw [hf, hg]
      omega
  exact hstep m (Nat.le_refl m)

private theorem antiParitySum_mod2_of_all_eq_head (m : Nat) (X : Mat (2 * m))
    (h0 : 0 < m)
    (heq : ∀ u : Fin m,
      isOddInt (X ⟨u.val, by omega⟩ ⟨2 * m - 1 - u.val, by omega⟩) =
      isOddInt (X ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩)) :
    antiParitySum m X % 2 =
      ((m : Int) * (X ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩ % 2)) % 2 := by
  unfold antiParitySum
  let head : Int := X ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩ % 2
  let f : Nat → Int := fun k =>
    if _hk : k < m then X ⟨k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩ % 2 else 0
  change sumNat m f % 2 = ((m : Int) * head) % 2
  have hstep : ∀ r, r ≤ m → sumNat r f = (r : Int) * head := by
    intro r hr
    induction r with
    | zero => change (0 : Int) = (0 : Int) * head; omega
    | succ n ih =>
      have hn : n < m := by omega
      have hu := congrArg boolToInt (heq ⟨n, hn⟩)
      rw [boolToInt_isOddInt, boolToInt_isOddInt] at hu
      have hf : f n = head := by
        dsimp only [f, head]; rw [dite_eq_left hn]; exact hu
      change sumNat n f + f n = ((n + 1 : Nat) : Int) * head
      rw [ih (by omega), hf, Int.natCast_add n 1, Int.add_mul]
      exact congrArg ((n : Int) * head + ·) (Int.one_mul head).symm
  rw [hstep m (Nat.le_refl m)]

/-- Universal defect-free model for all `m ≥ 1`: stores `tauMod4Hom` in `z4`
    and direct tail bits `antiBit u` (`1 ≤ u < m`) in `z2AntiDiff`. -/
def universalHomModel (m : Nat) (hm : 1 ≤ m) (X : Mat (2 * m)) : AbelianModel m :=
  { groupHomModel m hm X with
    z2AntiDiff := fun u =>
      if 1 ≤ u.val then (decodeBitSyndrome m X).antiBit u else false }

/-- Unconditional additivity of `universalHomModel` for all `m ≥ 1` (even and odd). -/
theorem universalHomModel_matAdd (m : Nat) (hm : 1 ≤ m) (X Y : Mat (2 * m)) :
    universalHomModel m hm (matAdd X Y) =
      AbelianModel.add (universalHomModel m hm X) (universalHomModel m hm Y) := by
  have hbase := groupHomModel_matAdd m hm X Y
  dsimp only [groupHomModel, AbelianModel.add] at hbase
  dsimp only [universalHomModel, groupHomModel, AbelianModel.add]
  congr 1
  · exact congrArg AbelianModel.z4 hbase
  · exact congrArg AbelianModel.z2PairUpper hbase
  · exact congrArg AbelianModel.z2PairCross hbase
  · funext u
    by_cases hu : 1 ≤ u.val
    · rw [ite_eq_left hu, ite_eq_left hu, ite_eq_left hu]
      exact EvenClifford08GroupLawAndHigher.decode_antiBit_add m X Y u
    · rw [ite_eq_right hu, ite_eq_right hu, ite_eq_right hu]; rfl

/-- If `tauM m X % 4 = 0` and all tail anti-diagonal entries (`1 ≤ k < m`) are even,
    then the head entry `k = 0` is automatically even for every `m ≥ 1`. -/
theorem head_even_of_tau_and_tail_even (m : Nat) (hm : 1 ≤ m) (X : Mat (2 * m))
    (htau : tauM m X % 4 = 0)
    (htail : ∀ (k : Nat) (_hk1 : 1 ≤ k) (_hkm : k < m),
      X ⟨k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩ % 2 = 0) :
    X ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩ % 2 = 0 := by
  have hsplit := antiParitySum_eq_head_add_tail m hm X
  have hmod2 := antiParitySum_mod2_eq_tauM_mod2 m X
  have htail0 : tailAntiParitySum m X = 0 := by
    unfold tailAntiParitySum
    let fTail : Nat → Int := fun k =>
      if hk : 1 ≤ k ∧ k < m then
        X ⟨k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩ % 2
      else 0
    change sumNat m fTail = 0
    have hz : ∀ r, r ≤ m → sumNat r fTail = 0 := by
      intro r hr
      induction r with
      | zero => rfl
      | succ n ih =>
        change sumNat n fTail + fTail n = 0
        rw [ih (by omega), Int.zero_add]
        dsimp only [fTail]
        by_cases hc : 1 ≤ n ∧ n < m
        · rw [dite_eq_left hc]; exact htail n hc.1 hc.2
        · rw [dite_eq_right hc]
    exact hz m (Nat.le_refl m)
  omega

private theorem tailAntiParitySum_eq_zero_of_even (m : Nat) (X : Mat (2 * m))
    (htail : ∀ (k : Nat) (_hk1 : 1 ≤ k) (_hkm : k < m),
      X ⟨k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩ % 2 = 0) :
    tailAntiParitySum m X = 0 := by
  unfold tailAntiParitySum
  let fTail : Nat → Int := fun k =>
    if hk : 1 ≤ k ∧ k < m then
      X ⟨k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩ % 2
    else 0
  change sumNat m fTail = 0
  have hz : ∀ r, r ≤ m → sumNat r fTail = 0 := by
    intro r hr
    induction r with
    | zero => rfl
    | succ n ih =>
      change sumNat n fTail + fTail n = 0
      rw [ih (by omega), Int.zero_add]
      dsimp only [fTail]
      by_cases hc : 1 ≤ n ∧ n < m
      · rw [dite_eq_left hc]; exact htail n hc.1 hc.2
      · rw [dite_eq_right hc]
  exact hz m (Nat.le_refl m)

/-- Exact characterization of the kernel of `universalHomModel` for every `m ≥ 1`
    (both even and odd): vanishing of `universalHomModel` is equivalent to
    `tauM m X % 4 = 0`, evenness of all anti-diagonal entries `0 ≤ k < m`,
    and vanishing of the `z2PairUpper` and `z2PairCross` slots. -/
theorem universalHomModel_eq_zero_iff_syndrome (m : Nat) (hm : 1 ≤ m) (X : Mat (2 * m)) :
    universalHomModel m hm X = AbelianModel.zero m ↔
      tauM m X % 4 = 0 ∧
      (∀ u : Fin m, (decodeBitSyndrome m X).antiBit u = false) ∧
      (universalHomModel m hm X).z2PairUpper = (AbelianModel.zero m).z2PairUpper ∧
      (universalHomModel m hm X).z2PairCross = (AbelianModel.zero m).z2PairCross := by
  have hm0 : 0 < m := by omega
  constructor
  · intro hU
    have hz4 : tauMod4Hom m X = ⟨0, by omega⟩ := congrArg AbelianModel.z4 hU
    have htau4 : tauM m X % 4 = 0 := by
      have hval := congrArg Fin.val hz4
      dsimp only [tauMod4Hom] at hval
      have hge := Int.emod_nonneg (tauM m X) (by omega : (4 : Int) ≠ 0)
      omega
    have htailBool : ∀ u : Fin m, 1 ≤ u.val →
        (decodeBitSyndrome m X).antiBit u = false := by
      intro u hu
      have hslot := congrFun (congrArg AbelianModel.z2AntiDiff hU) u
      dsimp only [universalHomModel, AbelianModel.zero] at hslot
      rwa [ite_eq_left hu] at hslot
    have htailEven : ∀ (k : Nat) (_hk1 : 1 ≤ k) (_hkm : k < m),
        X ⟨k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩ % 2 = 0 := by
      intro k hk1 hkm
      have hb := congrArg boolToInt (htailBool ⟨k, hkm⟩ hk1)
      dsimp only [decodeBitSyndrome] at hb
      rwa [boolToInt_isOddInt] at hb
    have hheadEven := head_even_of_tau_and_tail_even m hm X htau4 htailEven
    refine ⟨htau4, ?_, congrArg AbelianModel.z2PairUpper hU,
      congrArg AbelianModel.z2PairCross hU⟩
    intro u
    by_cases hu : 1 ≤ u.val
    · exact htailBool u hu
    · have hu0 : u = ⟨0, hm0⟩ := Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_not_le hu))
      rw [hu0]
      dsimp only [decodeBitSyndrome]
      have hb : boolToInt (isOddInt (X ⟨0, by omega⟩ ⟨2 * m - 1 - 0, by omega⟩)) = 0 := by
        rw [boolToInt_isOddInt]
        exact (congrArg (fun j : Fin (2 * m) => X ⟨0, by omega⟩ j % 2)
          (Fin.ext (Nat.sub_zero (2 * m - 1)))).trans hheadEven
      cases hc : isOddInt (X ⟨0, by omega⟩ ⟨2 * m - 1 - 0, by omega⟩) with
      | false => rfl
      | true => rw [hc] at hb; cases hb
  · rintro ⟨htau4, hanti, hU, hC⟩
    cases hM : universalHomModel m hm X with
    | mk mz4 mU mC mA =>
      have hz4 : mz4 = (AbelianModel.zero m).z4 := by
        have h1 : mz4 = (universalHomModel m hm X).z4 :=
          congrArg AbelianModel.z4 hM.symm
        rw [h1]
        apply Fin.ext
        dsimp only [universalHomModel, groupHomModel, tauMod4Hom, AbelianModel.zero]
        rw [htau4]; rfl
      have hU' : mU = (AbelianModel.zero m).z2PairUpper := by rw [← hU, hM]
      have hC' : mC = (AbelianModel.zero m).z2PairCross := by rw [← hC, hM]
      have hA' : mA = (AbelianModel.zero m).z2AntiDiff := by
        funext u
        have h1 : mA u = (universalHomModel m hm X).z2AntiDiff u :=
          congrFun (congrArg AbelianModel.z2AntiDiff hM.symm) u
        rw [h1]
        dsimp only [universalHomModel, AbelianModel.zero]
        by_cases hu : 1 ≤ u.val
        · rw [ite_eq_left hu]; exact hanti u
        · rw [ite_eq_right hu]
      cases hZ : AbelianModel.zero m with
      | mk zz4 zU zC zA =>
        rw [hZ] at hz4 hU' hC' hA'
        subst hz4; subst hU'; subst hC'; subst hA'; rfl

/-- For every `m ≥ 1` (both even and odd), `universalHomModel` vanishes on `X`
    if and only if `matrixToModel` vanishes on `X`. -/
theorem universalHomModel_eq_zero_iff_matrixToModel_eq_zero
    (m : Nat) (hm : 1 ≤ m) (X : Mat (2 * m)) :
    universalHomModel m hm X = AbelianModel.zero m ↔
      matrixToModel m hm X = AbelianModel.zero m := by
  have hm0 : 0 < m := by omega
  rw [universalHomModel_eq_zero_iff_syndrome m hm X]
  constructor
  · rintro ⟨htau4, hanti, hU, hC⟩
    have hheadEven : X ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩ % 2 = 0 := by
      have hb := congrArg boolToInt (hanti ⟨0, hm0⟩)
      dsimp only [decodeBitSyndrome] at hb
      rw [boolToInt_isOddInt] at hb
      exact (congrArg (fun j : Fin (2 * m) => X ⟨0, by omega⟩ j % 2)
        (Fin.ext (Nat.sub_zero (2 * m - 1)))).symm.trans hb
    have htailEven : ∀ (k : Nat) (_hk1 : 1 ≤ k) (_hkm : k < m),
        X ⟨k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩ % 2 = 0 := by
      intro k hk1 hkm
      have hb := congrArg boolToInt (hanti ⟨k, hkm⟩)
      dsimp only [decodeBitSyndrome] at hb
      rwa [boolToInt_isOddInt] at hb
    have htail0 : tailAntiParitySum m X = 0 :=
      tailAntiParitySum_eq_zero_of_even m X htailEven
    cases hM : matrixToModel m hm X with
    | mk mz4 mU mC mA =>
      have hz4 : mz4 = (AbelianModel.zero m).z4 := by
        have h1 : mz4 = (matrixToModel m hm X).z4 :=
          congrArg AbelianModel.z4 hM.symm
        rw [h1, matrixToModel_z4_eq_z4Invariant m hm X]
        apply Fin.ext
        dsimp only [z4Invariant, AbelianModel.zero]
        rw [htail0, Int.sub_zero, htau4]; rfl
      have hU' : mU = (AbelianModel.zero m).z2PairUpper := by
        have h1 : mU = (matrixToModel m hm X).z2PairUpper :=
          congrArg AbelianModel.z2PairUpper hM.symm
        exact h1.trans hU
      have hC' : mC = (AbelianModel.zero m).z2PairCross := by
        have h1 : mC = (matrixToModel m hm X).z2PairCross :=
          congrArg AbelianModel.z2PairCross hM.symm
        exact h1.trans hC
      have hA' : mA = (AbelianModel.zero m).z2AntiDiff := by
        funext u
        have h1 : mA u = (matrixToModel m hm X).z2AntiDiff u :=
          congrFun (congrArg AbelianModel.z2AntiDiff hM.symm) u
        rw [h1]
        dsimp only [matrixToModel, syndromeToModel, AbelianModel.zero]
        by_cases hu : u.val = 0
        · rw [ite_eq_left hu]
        · rw [ite_eq_right hu, hanti u, hanti ⟨0, hm0⟩]; rfl
      cases hZ : AbelianModel.zero m with
      | mk zz4 zU zC zA =>
        rw [hZ] at hz4 hU' hC' hA'
        subst hz4; subst hU'; subst hC'; subst hA'; rfl
  · intro hM
    have hU : (universalHomModel m hm X).z2PairUpper = (AbelianModel.zero m).z2PairUpper := by
      have h := congrArg AbelianModel.z2PairUpper hM
      exact h
    have hC : (universalHomModel m hm X).z2PairCross = (AbelianModel.zero m).z2PairCross := by
      have h := congrArg AbelianModel.z2PairCross hM
      exact h
    have hz4M : z4Invariant m X = (AbelianModel.zero m).z4 := by
      rw [← matrixToModel_z4_eq_z4Invariant m hm X, hM]
    have hdiff0 : (tauM m X - tailAntiParitySum m X) % 4 = 0 := by
      have hval := congrArg Fin.val hz4M
      dsimp only [z4Invariant, AbelianModel.zero] at hval
      have hge := Int.emod_nonneg (tauM m X - tailAntiParitySum m X) (by omega : (4 : Int) ≠ 0)
      omega
    have hheadEven : X ⟨0, by omega⟩ ⟨2 * m - 1, by omega⟩ % 2 = 0 := by
      have hsplit := antiParitySum_eq_head_add_tail m hm X
      have hmod2 := antiParitySum_mod2_eq_tauM_mod2 m X
      omega
    have h0 : (decodeBitSyndrome m X).antiBit ⟨0, hm0⟩ = false := by
      dsimp only [decodeBitSyndrome]
      have hb : boolToInt (isOddInt (X ⟨0, by omega⟩ ⟨2 * m - 1 - 0, by omega⟩)) = 0 := by
        rw [boolToInt_isOddInt]
        exact (congrArg (fun j : Fin (2 * m) => X ⟨0, by omega⟩ j % 2)
          (Fin.ext (Nat.sub_zero (2 * m - 1)))).trans hheadEven
      cases hc : isOddInt (X ⟨0, by omega⟩ ⟨2 * m - 1 - 0, by omega⟩) with
      | false => rfl
      | true => rw [hc] at hb; cases hb
    have hanti : ∀ u : Fin m, (decodeBitSyndrome m X).antiBit u = false := by
      intro u
      by_cases hu : u.val = 0
      · have hu0 : u = ⟨0, hm0⟩ := Fin.ext hu
        rwa [hu0]
      · have hdiffBit := congrFun (congrArg AbelianModel.z2AntiDiff hM) u
        dsimp only [matrixToModel, syndromeToModel, AbelianModel.zero] at hdiffBit
        rw [ite_eq_right hu, h0] at hdiffBit
        cases hbit : (decodeBitSyndrome m X).antiBit u with
        | false => rfl
        | true => rw [hbit] at hdiffBit; cases hdiffBit
    have htailEven : ∀ (k : Nat) (_hk1 : 1 ≤ k) (_hkm : k < m),
        X ⟨k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩ % 2 = 0 := by
      intro k hk1 hkm
      have hb := congrArg boolToInt (hanti ⟨k, hkm⟩)
      dsimp only [decodeBitSyndrome] at hb
      rwa [boolToInt_isOddInt] at hb
    have htail0 : tailAntiParitySum m X = 0 :=
      tailAntiParitySum_eq_zero_of_even m X htailEven
    refine ⟨by rw [htail0, Int.sub_zero] at hdiff0; exact hdiff0, hanti, hU, hC⟩

/-- On `universalHomModel`, the unused `u = 0` slot of `z2AntiDiff` is identically `false`. -/
theorem universalHomModel_z2AntiDiff_zero (m : Nat) (hm : 1 ≤ m) (X : Mat (2 * m)) :
    (universalHomModel m hm X).z2AntiDiff ⟨0, by omega⟩ = false := by
  dsimp only [universalHomModel]
  have hnot : ¬ (1 ≤ (0 : Nat)) := by omega
  exact ite_eq_right hnot

end EvenClifford12Z4Bridge

