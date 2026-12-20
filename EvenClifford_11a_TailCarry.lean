/-- Exact lift identity from `Z / 2Z` to `Z` (and hence `Z / 4Z`). -/
theorem parityNat_add_lift (x y : Int) :
    parityNat x + parityNat y = parityNat (x + y) + bitCarryMod4 x y := by
  rw [parityNat_eq_toNat, parityNat_eq_toNat, parityNat_eq_toNat, parityBool_add]
  unfold bitCarryMod4
  cases parityBool x <;> cases parityBool y <;> rfl

/-- 2-cocycle identity mod 4 ensuring associativity of the `Z / 4Z` extension. -/
theorem bitCarryMod4_cocycle_mod4 (x y z : Int) :
    (bitCarryMod4 x y + bitCarryMod4 (x + y) z) % 4 =
      (bitCarryMod4 y z + bitCarryMod4 x (y + z)) % 4 := by
  unfold bitCarryMod4
  rw [parityBool_add, parityBool_add]
  cases parityBool x <;> cases parityBool y <;> cases parityBool z <;> rfl

theorem bitCarryMod4_neg_self (x : Int) :
    bitCarryMod4 x (-x) = 2 * parityNat x := by
  rw [bitCarryMod4, parityBool_neg, parityNat_eq_toNat]
  cases parityBool x <;> rfl

end EvenClifford11a
