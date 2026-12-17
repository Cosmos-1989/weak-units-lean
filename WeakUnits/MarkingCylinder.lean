module
public import WeakUnits.EnrichedMapping

@[expose] public section

/-! # Attaching a mapping cylinder to every marked vertex in a simplicial presheaf -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

open Pasting.Cylinder (const)

/-- The intended instances are the globe collapses, one for each positive dimension. -/
structure Collapses (C : Cat) where
  kind : Type
  upper : kind → C.Obj
  lower : kind → C.Obj
  arrow : ∀ i, C.hom (upper i) (lower i)

structure Marks (B : Collapses C) (X : Pre C) where
  has : ∀ i, (X.obj (B.upper i)).obj 0 → Prop

namespace Marks
variable {B : Collapses C} (A : Marks B X)

abbrev Idx := Σ i, {v : (X.obj (B.upper i)).obj 0 // A.has i v}

def cell (a : A.Idx) (n) : (X.obj (B.upper a.1)).obj n :=
  (X.obj _).constant a.2.val n

def atCell (a : A.Idx) (f : C.hom x (B.upper a.1)) (n) :=
  (X.act f).app (A.cell a n)

theorem vertical (a : A.Idx) (f : C.hom x (B.upper a.1)) (u : Arrow m n) :
    (X.obj x).act u (A.atCell a f n) = A.atCell a f m :=
  ((X.act f).natural u _).symm.trans (congrArg (X.act f).app ((X.obj _).constant_natural _ _))

theorem horizontal (a : A.Idx) (f : C.hom x y) (g : C.hom y (B.upper a.1)) (n) :
    (X.act f).app (A.atCell a g n) = A.atCell a (C.mul f g) n :=
  X.comp _ _ _

inductive Piece (x : C.Obj) (n : Nat)
  | base : (X.obj x).obj n → Piece x n
  | bottom (a : A.Idx) : C.hom x (B.lower a.1) → Piece x n
  | tube (a : A.Idx) : C.hom x (B.upper a.1) → Arrow n 1 → Piece x n

inductive Glue (x : C.Obj) (n : Nat) : A.Piece x n → A.Piece x n → Prop
  | start (a : A.Idx) (f : C.hom x (B.upper a.1)) :
      Glue x n (.tube a f (const 0 n)) (.base (A.atCell a f n))
  | finish (a : A.Idx) (f : C.hom x (B.upper a.1)) :
      Glue x n (.tube a f (const 1 n)) (.bottom a (C.mul f (B.arrow a.1)))

abbrev PartAt (x : C.Obj) (n : Nat) := Quot (A.Glue x n)

def base (s : (X.obj x).obj n) : A.PartAt x n := Quot.mk _ (.base s)
def bottom (a : A.Idx) (f : C.hom x (B.lower a.1)) (n) : A.PartAt x n :=
  Quot.mk _ (.bottom a f)
def tube (a : A.Idx) (f : C.hom x (B.upper a.1)) (u : Arrow n 1) : A.PartAt x n :=
  Quot.mk _ (.tube a f u)

theorem start (a : A.Idx) (f : C.hom x (B.upper a.1)) (n) :
    A.tube a f (const 0 n) = A.base (A.atCell a f n) := Quot.sound (.start a f)

theorem finish (a : A.Idx) (f : C.hom x (B.upper a.1)) (n) :
    A.tube a f (const 1 n) = A.bottom a (C.mul f (B.arrow a.1)) n := Quot.sound (.finish a f)

end Marks
end WeakUnits.Theta
