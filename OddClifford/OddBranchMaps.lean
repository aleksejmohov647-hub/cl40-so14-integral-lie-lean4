import OddScalarExtension

/-!
Two explicit linear bijections preserving brackets, in matrix coordinates.
For the split branch the target is the K-span of pairs of integral skew
matrices. For the other branch it is the K-span of traceless skew-Hermitian
Gaussian integer matrices represented by pairs (real part, imaginary part).
The coefficient ring K is commutative and 2 is invertible.
-/
namespace OddScalar
open CliffordOdd CliffordOddStep19 OddTransfer Lean.Grind
attribute [local instance] Ring.intCast
variable {K : Type} [CommRing K] {m : Nat}

abbrev PairK (K : Type) (m : Nat) := MatrixK K m × MatrixK K m
def addP (X Y : PairK K m) : PairK K m := (plus X.1 Y.1,plus X.2 Y.2)
def mulP (s : K) (X : PairK K m) : PairK K m := (scale s X.1,scale s X.2)
def diff (A B : MatrixK K m) := plus A (scale (-1) B)

/-- true selects the two orthogonal factors, false selects the complex model. -/
def targetBracket (split : Bool) (X Y : PairK K m) : PairK K m :=
  if split then (bracket X.1 Y.1, bracket X.2 Y.2)
  else (diff (bracket X.1 Y.1) (bracket X.2 Y.2),
        plus (bracket X.1 Y.2) (bracket X.2 Y.1))

def coords (split : Bool) (A : MatrixK K (m+m)) : PairK K m :=
  let H := fun r c : Fin m => A (slot false r) (slot false c)
  let D := fun r c : Fin m => A (slot true r) (slot false c)
  if split then (plus H D,diff H D) else (H,D)

theorem coords_add (s : Bool) (A B : MatrixK K (m+m)) :
    coords s (plus A B) = addP (coords s A) (coords s B) := by
  cases s <;> apply Prod.ext <;> funext i j <;>
    simp [coords,addP,diff,plus,scale] <;> grind

theorem coords_scale (s : Bool) (k : K) (A : MatrixK K (m+m)) :
    coords s (scale k A) = mulP k (coords s A) := by
  cases s <;> apply Prod.ext <;> funext i j <;>
    simp [coords,mulP,diff,plus,scale] <;> grind

private theorem read_embed (e : Int) (X : BlockHD m) (b : Bool) (i j : Fin m) :
    embed K e X (slot b i) (slot false j) =
      Int.cast (if b then X.D i j else X.H i j) := by
  unfold embed liftM
  rw [← blockEntry_eq]
  cases b <;> rfl

theorem coords_split (X : BlockHD m) :
    coords true (embed K 1 X) = (liftM K (phiPlus X), liftM K (phiMinus X)) := by
  apply Prod.ext <;> funext i j <;>
    simp only [coords,ite_true,plus,diff,scale,read_embed,Bool.false_eq_true,ite_false,
      phiPlus,phiMinus,matAdd,matSub,liftM] <;> grind

theorem coords_complex (X : BlockHD m) :
    coords false (embed K (-1) X) = (liftM K X.H, liftM K X.D) := by
  apply Prod.ext <;> funext i j <;>
    simp only [coords,Bool.false_eq_true,ite_false,read_embed,ite_true,liftM]

private theorem pair_swap (s : Bool) (X Y : PairK K m) :
    targetBracket s X Y = mulP (-1) (targetBracket s Y X) := by
  have a := bracket_swap X.1 Y.1
  have b := bracket_swap X.1 Y.2
  have c := bracket_swap X.2 Y.1
  have d := bracket_swap X.2 Y.2
  cases s <;> simp only [targetBracket,mulP,Bool.false_eq_true,ite_false,ite_true,a,b,c,d]
  apply Prod.ext <;> funext i j <;> simp only [diff,plus,scale] <;> grind

private theorem pair_add (s : Bool) (X Y Z : PairK K m) :
    targetBracket s (addP X Y) Z = addP (targetBracket s X Z) (targetBracket s Y Z) := by
  cases s <;> simp only [targetBracket,addP,Bool.false_eq_true,ite_false,ite_true,bracket_add]
  apply Prod.ext <;> funext i j <;> simp only [diff,plus,scale] <;> grind

private theorem pair_scale (s : Bool) (k : K) (X Y : PairK K m) :
    targetBracket s (mulP k X) Y = mulP k (targetBracket s X Y) := by
  cases s <;> simp only [targetBracket,mulP,Bool.false_eq_true,ite_false,ite_true,bracket_scale]
  apply Prod.ext <;> funext i j <;> simp only [diff,plus,scale] <;> grind

def eps (s : Bool) : Int := if s then 1 else -1

private theorem base_comm (s : Bool) (X Y : BlockHD m) :
    coords s (bracket (embed K (eps s) X) (embed K (eps s) Y)) =
      targetBracket s (coords s (embed K (eps s) X)) (coords s (embed K (eps s) Y)) := by
  rw [embed_comm]
  cases s
  · simp only [eps,Bool.false_eq_true,ite_false,coords_complex,targetBracket,bracket_cast]
    apply Prod.ext <;> funext i j <;>
      simp only [diff,plus,scale,liftM,blockComm,matAdd,matScale,matComm,matSub,matMul,matCommN,matMulN] <;>
      grind
  · simp only [eps,ite_true,coords_split,targetBracket,bracket_cast]
    exact Prod.ext (congrArg (liftM K) (funext fun i => funext (phiPlus_comm X Y i)))
      (congrArg (liftM K) (funext fun i => funext (phiMinus_comm X Y i)))

def Pres (s : Bool) (A B : MatrixK K (m+m)) :=
  coords s (bracket A B) = targetBracket s (coords s A) (coords s B)

private theorem pres_swap {s : Bool} {A B : MatrixK K (m+m)} (h : Pres s A B) : Pres s B A := by
  unfold Pres at *
  rw [bracket_swap,coords_scale,h,← pair_swap]

private theorem pres_left {P : MatrixK K (m+m) → Prop} {s : Bool}
    {A B : MatrixK K (m+m)} (ha : Span P A) (h : ∀ X, P X → Pres s X B) :
    Pres s A B := by
  unfold Pres at *
  induction ha with
  | base hx => exact h _ hx
  | zero =>
    have hz : (fun _ _ => (0 : K) : MatrixK K (m+m)) = scale 0 B := by
      funext i j; unfold scale; grind
    rw [hz,bracket_scale,coords_scale,coords_scale,pair_scale]
    apply Prod.ext <;> funext i j <;> simp only [mulP,scale] <;> grind
  | add _ _ u v => rw [bracket_add,coords_add,coords_add,pair_add,u,v]
  | smul k _ u => rw [bracket_scale,coords_scale,coords_scale,pair_scale,u]

abbrev Source (K : Type) [CommRing K] (m : Nat) (s : Bool) :=
  Span (image K (eps s) (IsAdmissibleBlock (m:=m) (eps s)))

theorem coords_comm {s : Bool} {A B : MatrixK K (m+m)}
    (ha : Source K m s A) (hb : Source K m s B) :
    coords s (bracket A B) = targetBracket s (coords s A) (coords s B) := by
  apply pres_left ha
  rintro _ ⟨X,_,rfl⟩
  apply pres_swap
  apply pres_left hb
  rintro _ ⟨Y,_,rfl⟩
  exact base_comm s Y X

def basisPair (s : Bool) (U V : Mat m) : Prop :=
  if s then IsSkew U ∧ IsSkew V
  else IsSkewHermitian ⟨U,V⟩ ∧ IsTracelessComplex ⟨U,V⟩

inductive Target (K : Type) [CommRing K] (m : Nat) (s : Bool) : PairK K m → Prop where
 | base (U V : Mat m) : basisPair s U V → Target K m s (liftM K U,liftM K V)
 | zero : Target K m s (fun _ _ => 0,fun _ _ => 0)
 | add {X Y} : Target K m s X → Target K m s Y → Target K m s (addP X Y)
 | smul (k : K) {X} : Target K m s X → Target K m s (mulP k X)

private theorem zero_coords (s : Bool) :
    coords (m:=m) s (fun _ _ => (0:K)) = (fun _ _ => 0,fun _ _ => 0) := by
  cases s <;> apply Prod.ext <;> funext i j <;> simp [coords,plus,diff,scale] <;> grind

theorem maps_to {s : Bool} {A : MatrixK K (m+m)}
    (ha : Source K m s A) : Target K m s (coords s A) := by
  induction ha with
  | zero => rw [zero_coords]; exact .zero
  | add _ _ u v => rw [coords_add]; exact .add u v
  | smul k _ u => rw [coords_scale]; exact .smul k u
  | base h =>
    obtain ⟨X,hx,rfl⟩ := h
    cases s
    · change IsAdmissibleBlock (-1) X at hx
      rw [show eps false = -1 from rfl,coords_complex]
      exact .base _ _ (psiSU_mem_su hx.1 hx.2.1 (hx.2.2 rfl))
    · change IsAdmissibleBlock 1 X at hx
      rw [show eps true = 1 from rfl,coords_split]
      apply Target.base
      change IsSkew _ ∧ IsSkew _
      constructor <;> intro i j <;>
        have hh := hx.1 i j <;> have hd := hx.2.1 i j <;>
        simp only [phiPlus,phiMinus,matAdd,matSub,Int.one_mul] at hd ⊢ <;> omega

theorem onto (half : K) (hh : half * 2 = 1) {s : Bool} {Z : PairK K m}
    (hz : Target K m s Z) : ∃ A, Source K m s A ∧ coords s A = Z := by
  induction hz with
  | zero => exact ⟨_,.zero,zero_coords s⟩
  | add _ _ u v =>
    obtain ⟨A,ha,rfl⟩ := u
    obtain ⟨B,hb,rfl⟩ := v
    exact ⟨_,.add ha hb,coords_add s A B⟩
  | smul k _ u =>
    obtain ⟨A,ha,rfl⟩ := u
    exact ⟨_,.smul k ha,coords_scale s k A⟩
  | base U V h =>
    cases s
    · change IsSkewHermitian ⟨U,V⟩ ∧ IsTracelessComplex ⟨U,V⟩ at h
      have ha : IsAdmissibleBlock (-1) ⟨U,V⟩ := by
        refine ⟨h.1.1,?_,fun _ => h.2.2⟩
        intro i j
        simp only [Int.neg_one_mul,Int.neg_neg]
        exact h.1.2 i j
      exact ⟨_,.base ⟨_,ha,rfl⟩,coords_complex ⟨U,V⟩⟩
    · change IsSkew U ∧ IsSkew V at h
      let X : BlockHD m := ⟨matAdd U V,matSub U V⟩
      have ha : IsAdmissibleBlock 1 X := by
        refine ⟨?_,?_,by intro h; omega⟩ <;> intro i j <;>
          simp only [X,matAdd,matSub,h.1 i j,h.2 i j,Int.one_mul] <;> omega
      refine ⟨scale half (embed K 1 X),.smul _ (.base ⟨X,ha,rfl⟩),?_⟩
      rw [coords_scale,coords_split]
      apply Prod.ext <;> funext i j <;>
        simp only [mulP,scale,liftM,X,phiPlus,phiMinus,matAdd,matSub] <;> grind

private theorem shape {s : Bool} {A : MatrixK K (m+m)} (ha : Source K m s A)
    (i j : Fin m) :
    A (slot true i) (slot true j) = A (slot false i) (slot false j) ∧
    A (slot false i) (slot true j) = Int.cast (eps s) * A (slot true i) (slot false j) := by
  induction ha with
  | base h =>
    obtain ⟨X,_,rfl⟩ := h
    simp only [embed,liftM,← blockEntry_eq,blockEntry,Bool.false_eq_true,
      Bool.true_eq_false,ite_false,ite_true] <;> grind
  | zero => grind
  | add _ _ u v => unfold plus; grind
  | smul _ _ u => unfold scale; grind

private theorem recover (half : K) (hh : half * 2 = 1) (a b c d : K)
    (u : a + b = c + d) (v : a + -1*b = c + -1*d) : a = c ∧ b = d := by
  have p (x y : K) : half*((x+y)+(x + -1*y)) = x := by grind
  have q (x y : K) : half*((x+y)-(x + -1*y)) = y := by grind
  exact ⟨(p a b).symm.trans (by rw [u,v,p]), (q a b).symm.trans (by rw [u,v,q])⟩

theorem injective (half : K) (hh : half * 2 = 1) {s : Bool} {A B : MatrixK K (m+m)}
    (ha : Source K m s A) (hb : Source K m s B) (h : coords s A = coords s B) : A = B := by
  funext r c
  obtain ⟨a,i,rfl⟩ := slots r
  obtain ⟨b,j,rfl⟩ := slots c
  have h1 := congrFun (congrFun (congrArg Prod.fst h) i) j
  have h2 := congrFun (congrFun (congrArg Prod.snd h) i) j
  have hA := shape ha i j
  have hB := shape hb i j
  have h0 : A (slot false i) (slot false j) = B (slot false i) (slot false j) ∧
      A (slot true i) (slot false j) = B (slot true i) (slot false j) := by
    cases s
    · exact ⟨h1,h2⟩
    · exact recover half hh _ _ _ _ h1 h2
  cases a <;> cases b <;> grind

/-- The concrete word-generated algebra over K. -/
abbrev WordLie (K : Type) [CommRing K] (n : Nat) :=
  Lie (image K (volumeEps n) (fromWords n))

/-- A coordinate-level linear bijection preserving commutators.
    Target is specified by a linear span, independently of WordLie.
    For n = 3 mod 4 use (H+D,H-D), otherwise use (H,D) for H+iD. -/
theorem odd_branch_certificate (half : K) (hh : half * 2 = 1)
    {n : Nat} (hn : 3 ≤ n) (ho : n%2 = 1) :
    let s := decide (n%4 = 3)
    let m := pairCount n
    (∀ A, WordLie K n A → Target K m s (coords s A)) ∧
    (∀ Z, Target K m s Z → ∃ A, WordLie K n A ∧ coords s A = Z) ∧
    (∀ A B, WordLie K n A → WordLie K n B → coords s A = coords s B → A = B) ∧
    (∀ A B : MatrixK K (m+m), coords s (plus A B) = addP (coords s A) (coords s B)) ∧
    (∀ k : K, ∀ A : MatrixK K (m+m), coords s (scale k A) = mulP k (coords s A)) ∧
    (∀ A B, WordLie K n A → WordLie K n B →
      coords s (bracket A B) = targetBracket s (coords s A) (coords s B)) := by
  let s := decide (n%4 = 3)
  have he : volumeEps n = eps s := by
    by_cases h : n%4 = 3
    · simp [volumeEps_mod4_three n h,eps,s,h]
    · simp [volumeEps_mod4_one n (by omega),eps,s,h]
  have hs : WordLie K n = Source K (pairCount n) s := by
    funext A
    apply propext
    unfold WordLie Source
    rw [odd_scalar_span half hh hn ho,he]
  dsimp only
  rw [hs]
  exact ⟨fun _ => maps_to,fun _ => onto half hh,fun _ _ => injective half hh,
    coords_add s,coords_scale s,fun _ _ => coords_comm⟩

#print axioms odd_branch_certificate
end OddScalar
