import Kritov_11_IntegralLatticeCl40

namespace IntegralLatticeCl40

def K013 := (packGrid (matSmul 4 F013)).get
theorem hK013 : InLieSpan5 K013 := InLieSpan5.congr (by intro i j; rfl) four_F013_in_L5

def AB1p := matAdd A1 B1; def AB1m := matSub A1 B1
def AB2p := matAdd A2 B2; def AB2m := matSub A2 B2
def AB3p := matAdd A3 B3; def AB3m := matSub A3 B3

theorem h1p : InLieSpan5 AB1p := InLieSpan5.add InLieSpan5.genA1 B1_in_L5
theorem h1m : InLieSpan5 AB1m := InLieSpan5.sub InLieSpan5.genA1 B1_in_L5
theorem h2p : InLieSpan5 AB2p := InLieSpan5.add InLieSpan5.genA2 B2_in_L5
theorem h2m : InLieSpan5 AB2m := InLieSpan5.sub InLieSpan5.genA2 B2_in_L5
theorem h3p : InLieSpan5 AB3p := InLieSpan5.add InLieSpan5.genA3 B3_in_L5
theorem h3m : InLieSpan5 AB3m := InLieSpan5.sub InLieSpan5.genA3 B3_in_L5

def X1 := (packGrid (matComm AB1p K013)).get; def AX1 := (packGrid (matComm A0 X1)).get
def Y1 := (packGrid (matComm AB1m K013)).get; def AY1 := (packGrid (matComm A0 Y1)).get
def X2 := (packGrid (matComm AB2p K013)).get; def AX2 := (packGrid (matComm A0 X2)).get
def Y2 := (packGrid (matComm AB2m K013)).get; def AY2 := (packGrid (matComm A0 Y2)).get
def X3 := (packGrid (matComm AB3p K013)).get; def AX3 := (packGrid (matComm A0 X3)).get
def Y3 := (packGrid (matComm AB3m K013)).get; def AY3 := (packGrid (matComm A0 Y3)).get

set_option maxRecDepth 2000000 in
theorem x1_in  : InLieSpan5 X1  := InLieSpan5.congr (by intro i j; decide) (InLieSpan5.comm h1p hK013)
set_option maxRecDepth 2000000 in
theorem ax1_in : InLieSpan5 AX1 := InLieSpan5.congr (by intro i j; decide) (InLieSpan5.comm InLieSpan5.genA0 x1_in)
set_option maxRecDepth 2000000 in
theorem y1_in  : InLieSpan5 Y1  := InLieSpan5.congr (by intro i j; decide) (InLieSpan5.comm h1m hK013)
set_option maxRecDepth 2000000 in
theorem ay1_in : InLieSpan5 AY1 := InLieSpan5.congr (by intro i j; decide) (InLieSpan5.comm InLieSpan5.genA0 y1_in)
set_option maxRecDepth 2000000 in
theorem x2_in  : InLieSpan5 X2  := InLieSpan5.congr (by intro i j; decide) (InLieSpan5.comm h2p hK013)
set_option maxRecDepth 2000000 in
theorem ax2_in : InLieSpan5 AX2 := InLieSpan5.congr (by intro i j; decide) (InLieSpan5.comm InLieSpan5.genA0 x2_in)
set_option maxRecDepth 2000000 in
theorem y2_in  : InLieSpan5 Y2  := InLieSpan5.congr (by intro i j; decide) (InLieSpan5.comm h2m hK013)
set_option maxRecDepth 2000000 in
theorem ay2_in : InLieSpan5 AY2 := InLieSpan5.congr (by intro i j; decide) (InLieSpan5.comm InLieSpan5.genA0 y2_in)
set_option maxRecDepth 2000000 in
theorem x3_in  : InLieSpan5 X3  := InLieSpan5.congr (by intro i j; decide) (InLieSpan5.comm h3p hK013)
set_option maxRecDepth 2000000 in
theorem ax3_in : InLieSpan5 AX3 := InLieSpan5.congr (by intro i j; decide) (InLieSpan5.comm InLieSpan5.genA0 x3_in)
set_option maxRecDepth 2000000 in
theorem y3_in  : InLieSpan5 Y3  := InLieSpan5.congr (by intro i j; decide) (InLieSpan5.comm h3m hK013)
set_option maxRecDepth 2000000 in
theorem ay3_in : InLieSpan5 AY3 := InLieSpan5.congr (by intro i j; decide) (InLieSpan5.comm InLieSpan5.genA0 y3_in)

def edgeMat (u v : Idx) : Mat14 :=
  if u.val == 0 && v.val == 13 then K013
  else if u.val == 0 && v.val == 11 then X1
  else if u.val == 0 && v.val == 12 then matSmul (-1) AX1
  else if u.val == 0 && v.val == 9  then matSmul (-1) X2
  else if u.val == 0 && v.val == 10 then AX2
  else if u.val == 0 && v.val == 5  then X3
  else if u.val == 0 && v.val == 6  then matSmul (-1) AX3
  else if u.val == 2 && v.val == 13 then matSmul (-1) Y1
  else if u.val == 1 && v.val == 13 then AY1
  else if u.val == 4 && v.val == 13 then matSmul (-1) Y2
  else if u.val == 3 && v.val == 13 then AY2
  else if u.val == 8 && v.val == 13 then matSmul (-1) Y3
  else if u.val == 7 && v.val == 13 then AY3
  else fun _ _ => 0

def edgeW (u v : Idx) : Int := if u.val == 0 && v.val == 13 then 4 else 8

def isTreeEdge (u v : Idx) : Bool :=
  (u.val == 0 && [5, 6, 9, 10, 11, 12, 13].contains v.val) ||
  (v.val == 13 && [1, 2, 3, 4, 7, 8].contains u.val)

theorem treeEdge_in {u v : Idx} (h : isTreeEdge u v = true) :
    InLieSpan5 (matSmul (edgeW u v) (F u v)) := by
  have hm : InLieSpan5 (edgeMat u v) := by
    fin_cases u <;> fin_cases v <;> simp [isTreeEdge] at h <;> simp [edgeMat] <;>
      first | exact hK013 | exact x1_in | exact ay1_in | exact ax2_in | exact x3_in

            | exact ay2_in | exact ay3_in | exact InLieSpan5.smul (-1) ax1_in
            | exact InLieSpan5.smul (-1) x2_in | exact InLieSpan5.smul (-1) ax3_in
            | exact InLieSpan5.smul (-1) y1_in | exact InLieSpan5.smul (-1) y2_in
            | exact InLieSpan5.smul (-1) y3_in
  have heq : ∀ i j, edgeMat u v i j = matSmul (edgeW u v) (F u v) i j := by
    fin_cases u <;> fin_cases v <;> simp [isTreeEdge] at h <;> intro i j <;> decide
  exact InLieSpan5.congr heq hm

theorem inL5_swap {c : Int} {u v : Idx} (h : InLieSpan5 (matSmul c (F u v))) :
    InLieSpan5 (matSmul c (F v u)) := by
  refine InLieSpan5.congr ?_ (InLieSpan5.smul (-1) h)
  intro i j; simp only [matSmul, F]; split <;> split <;> simp_all <;> omega

theorem inL5_path {a b : Int} {u v w : Idx} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (h1 : InLieSpan5 (matSmul a (F u v))) (h2 : InLieSpan5 (matSmul b (F v w))) :
    InLieSpan5 (matSmul (a * b) (F u w)) := by
  refine InLieSpan5.congr ?_ (InLieSpan5.comm h1 h2)
  have hF : ∀ i j, matComm (F u v) (F v w) i j = F u w i j := by
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all <;> intro i j <;> decide
  intro i j; simp only [matComm, matSub, matMul, matSmul, sum14] at hF ⊢
  have hl : ∀ k, (a * F u v i k) * (b * F v w k j) - (b * F v w i k) * (a * F u v k j) =
      (a * b) * (F u v i k * F v w k j - F v w i k * F u v k j) := by
    intro k; simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm, ← Int.mul_sub]
  simp only [hl, ← Int.mul_add]; exact congrArg (a * b * ·) (hF i j)

theorem all_91_256_in_L5 : ∀ u v : Idx, u < v → InLieSpan5 (matSmul 256 (F u v)) := by
  intro u v huv; have hne := Fin.ne_of_lt huv
  let c0 : Idx := ⟨0, by decide⟩; let c13 : Idx := ⟨13, by decide⟩
  have e013 := treeEdge_in (u := c0) (v := c13) rfl; have e130 := inL5_swap e013
  have vp : ∀ x : Idx, x = c0 ∨ x = c13 ∨ isTreeEdge c0 x = true ∨ isTreeEdge x c13 = true := by
    intro x; fin_cases x <;> decide
  have sc : ∀ {d u v}, 256 % d = 0 → InLieSpan5 (matSmul d (F u v)) → InLieSpan5 (matSmul 256 (F u v)) := by
    intro d u v hd h; refine InLieSpan5.congr ?_ (InLieSpan5.smul (256 / d) h)
    intro i j; simp only [matSmul]; rw [← Int.mul_assoc, Int.ediv_mul_cancel (Int.dvd_iff_emod_eq_zero.mpr hd)]
  rcases vp u with rfl | rfl | hu0 | hu13 <;> rcases vp v with rfl | rfl | hv0 | hv13
  · exact absurd rfl hne
  · exact sc rfl e013
  · exact sc rfl (treeEdge_in hv0)
  · exact sc rfl (inL5_path (by decide) (by intro h; subst h; revert hv13; decide) hne e013 (inL5_swap (treeEdge_in hv13)))
  · exact sc rfl e130
  · exact absurd rfl hne
  · exact sc rfl (inL5_path (by decide) (by intro h; subst h; revert hv0; decide) hne e130 (treeEdge_in hv0))
  · exact sc rfl (inL5_swap (treeEdge_in hv13))
  · exact sc rfl (inL5_swap (treeEdge_in hu0))
  · exact sc rfl (inL5_path (by intro h; subst h; revert hu0; decide) (by decide) hne (inL5_swap (treeEdge_in hu0)) e013)
  · exact sc rfl (inL5_path (by intro h; subst h; revert hu0; decide) (by intro h; subst h; revert hv0; decide) hne (inL5_swap (treeEdge_in hu0)) (treeEdge_in hv0))
  · have h1 := inL5_path (by intro h; subst h; revert hu0; decide) (by decide) (by intro h; subst h; revert hu0; decide) (inL5_swap (treeEdge_in hu0)) e013
    exact sc rfl (inL5_path (by intro h; subst h; revert hu0; decide) (by intro h; subst h; revert hv13; decide) hne h1 (inL5_swap (treeEdge_in hv13)))
  · exact sc rfl (inL5_path (by intro h; subst h; revert hu13; decide) (by decide) hne (treeEdge_in hu13) e130)
  · exact sc rfl (treeEdge_in hu13)
  · have h1 := inL5_path (by intro h; subst h; revert hu13; decide) (by decide) (by intro h; subst h; revert hu13; decide) (treeEdge_in hu13) e130
    exact sc rfl (inL5_path (by intro h; subst h; revert hu13; decide) (by intro h; subst h; revert hv0; decide) hne h1 (treeEdge_in hv0))
  · exact sc rfl (inL5_path (by intro h; subst h; revert hu13; decide) (by intro h; subst h; revert hv13; decide) hne (treeEdge_in hu13) (inL5_swap (treeEdge_in hv13)))

end IntegralLatticeCl40
