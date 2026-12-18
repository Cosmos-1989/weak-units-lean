module
public import WeakUnits.AttachingTests
public import WeakUnits.VariableLifting
public import WeakUnits.HornCriterion

@[expose] public section

/-! # Two simplicial directions and their diagonal -/
namespace WeakUnits.Theta
open Site

open Pasting
namespace Bisimplex
variable {a b c k l m n : Nat}

abbrev delta : Cat where
  Obj := Nat
  hom := Arrow
  unit := Arrow.ident
  mul f g := f.comp g
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  pt := 0
  last := Arrow.drop
  unique f := Arrow.ext fun i h => Nat.eq_zero_of_le_zero (f.bound i h)

variable {X Y Z : Pre delta}

def row (X : Pre delta) (m : Nat) : Simp where
  obj n := (X.obj n).obj m
  act u t := (X.act u).app t
  ident t := X.ident t
  comp u v t := X.comp u v t

def rowMap (f : Transform X Y) (m : Nat) : Map (row X m) (row Y m) where
  app t := (f.val _).app t
  natural u t := f.natural u t

def read (X : Pre delta) (u : Arrow a m) (v : Arrow b n) (t : (X.obj m).obj n) :
    (X.obj a).obj b :=
  (X.obj a).act v ((X.act u).app t)

theorem read_id (t : (X.obj m).obj n) :
    read X (Arrow.ident m) (Arrow.ident n) t = t :=
  ((X.obj m).ident _).trans (X.ident t)

theorem read_comp (X : Pre delta) (u : Arrow a k) (v : Arrow b l)
    (r : Arrow k m) (s : Arrow l n) (t : (X.obj m).obj n) :
    read X u v (read X r s t) = read X (u.comp r) (v.comp s) t := by
  unfold read
  rw [(X.act u).natural,(X.obj a).comp,X.comp u r t]

theorem read_map (f : Transform X Y) (u : Arrow a m) (v : Arrow b n) (t : (X.obj m).obj n) :
    (f.val a).app (read X u v t) = read Y u v ((f.val m).app t) := by
  unfold read
  rw [(f.val a).natural,f.natural u t]

def diag (X : Pre delta) : Simp where
  obj n := (X.obj n).obj n
  act u t := read X u u t
  ident t := read_id t
  comp u v t := read_comp X u u v v t

def diagMap (f : Transform X Y) : Map (diag X) (diag Y) where
  app t := (f.val _).app t
  natural u t := read_map f u u t

def asSet (K : Simp) : SetPre delta where
  obj := K.obj
  res := K.act
  ident := K.ident
  comp := K.comp

end Bisimplex
end WeakUnits.Theta
