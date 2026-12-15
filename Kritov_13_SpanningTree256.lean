namespace IntegralLatticeCl40

abbrev Idx := Fin 14
abbrev Mat14 := Idx → Idx → Int

def matAdd (X Y : Mat14) : Mat14 := fun i j => X i j + Y i j
def matSub (X Y : Mat14) : Mat14 := fun i j => X i j - Y i j
def matSmul (c : Int) (X : Mat14) : Mat14 := fun i j => c * X i j

def sum14 (f : Idx → Int) : Int :=
  f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
  f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ +
  f ⟨8, by decide⟩ + f ⟨9, by decide⟩ + f ⟨10, by decide⟩ + f ⟨11, by decide⟩ +
  f ⟨12, by decide⟩ + f ⟨13, by decide⟩

def matMul (X Y : Mat14) : Mat14 := fun i j => sum14 (fun k => X i k * Y k j)
def matComm (X Y : Mat14) : Mat14 := matSub (matMul X Y) (matMul Y X)

def F (u v : Idx) : Mat14 := fun i j =>
  if u = v then 0 else if i = u && j = v then 1 else if i = v && j = u then -1 else 0

structure Row14 where
  c0 : Int; c1 : Int; c2 : Int; c3 : Int; c4 : Int; c5 : Int; c6 : Int
  c7 : Int; c8 : Int; c9 : Int; c10 : Int; c11 : Int; c12 : Int; c13 : Int

def Row14.get (r : Row14) (j : Idx) : Int :=
  match j.val with

  | 0 => r.c0 | 1 => r.c1 | 2 => r.c2 | 3 => r.c3 | 4 => r.c4 | 5 => r.c5 | 6 => r.c6
  | 7 => r.c7 | 8 => r.c8 | 9 => r.c9 | 10 => r.c10 | 11 => r.c11 | 12 => r.c12 | _ => r.c13

structure Grid14 where
  r0 : Row14; r1 : Row14; r2 : Row14; r3 : Row14; r4 : Row14; r5 : Row14; r6 : Row14
  r7 : Row14; r8 : Row14; r9 : Row14; r10 : Row14; r11 : Row14; r12 : Row14; r13 : Row14

def Grid14.get (g : Grid14) (i j : Idx) : Int :=
  (match i.val with

  | 0 => g.r0 | 1 => g.r1 | 2 => g.r2 | 3 => g.r3 | 4 => g.r4 | 5 => g.r5 | 6 => g.r6
  | 7 => g.r7 | 8 => g.r8 | 9 => g.r9 | 10 => g.r10 | 11 => g.r11 | 12 => g.r12 | _ => g.r13).get j
