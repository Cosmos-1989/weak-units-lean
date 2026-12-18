module
public import WeakUnits.AttachingTests

@[expose] public section

/-! # Well-founded trees of attached simplices and the action on their faces -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace SmallObject
noncomputable section
open Classical

variable {I : Type} {J : I → Test C} {i : I}

/-- A node remembers the entire attaching map, including all its simplices.
Only a simplex outside the attaching subobject creates a fresh cell. -/
inductive Raw (J : I → Test C) (X : Pre C) : C.Obj → Nat → Type where
  | old {x : C.Obj} {n : Nat} (t : (X.obj x).obj n) : Raw J X x n
  | add {x : C.Obj} {n : Nat} (i : I)
      (a : ∀ {y m}, ((J i).src.obj y).obj m → Raw J X y m)
      (t : ((J i).dst.obj x).obj n) (h : ¬ (J i).Old t) : Raw J X x n

namespace Raw

abbrev Input (J : I → Test C) (X : Pre C) (i : I) := HomSet (J i).src (Raw J X)

variable (a : Input J X i)
def plug (a : Input J X i) (t : ((J i).dst.obj x).obj n) : Raw J X x n :=
  if h : (J i).Old t then a ((J i).read h) else .add i a t h

theorem inside (u : ((J i).src.obj x).obj n) : plug a (((J i).inc.val x).app u) = a u := by
  unfold plug
  rw [dite_eq_left ((J i).source u),(J i).preimage]

theorem outside (t : ((J i).dst.obj x).obj n) (h : ¬ (J i).Old t) :
    plug a t = .add i a t h := dite_eq_right h

def vert (u : Arrow m n) : Raw J X x n → Raw J X x m
  | .old t => .old ((X.obj x).act u t)
  | .add i a t _ => plug a (((J i).dst.obj x).act u t)

def horiz (f : C.hom x y) : Raw J X y n → Raw J X x n
  | .old t => .old ((X.act f).app t)
  | .add i a t _ => plug a (((J i).dst.act f).app t)

structure Compatible (a : Input J X i) : Prop where
  v : ∀ {x m n} (u : Arrow m n) (t : ((J i).src.obj x).obj n),
    vert u (a t) = a (((J i).src.obj x).act u t)
  h : ∀ {x y n} (f : C.hom x y) (t : ((J i).src.obj y).obj n),
    horiz f (a t) = a (((J i).src.act f).app t)

inductive Good : ∀ {x n}, Raw J X x n → Prop where
  | old {x : C.Obj} {n : Nat} (t : (X.obj x).obj n) : Good (.old t)
  | add {x : C.Obj} {n : Nat} {i : I} {a : Input J X i} (g : ∀ {y m} (t : ((J i).src.obj y).obj m), Good (a t))
      (b : Compatible a) (t : ((J i).dst.obj x).obj n) (h : ¬ (J i).Old t) :
      Good (.add i a t h)

end Raw
end
end SmallObject
end WeakUnits.Theta
