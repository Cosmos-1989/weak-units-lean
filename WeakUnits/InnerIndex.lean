module
public import WeakUnits.CompleteRectangle

@[expose] public section

/-! # Rows of a diagram with an extra simplicial direction -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Rect
noncomputable section
namespace Prolong
open Unital (outer)
open Pasting (SimpIso)
open Ran (identical)
variable {s t r : C.Obj} {a b d : Nat}

namespace Full


namespace InnerIndex
open Ran
variable {Y Z : Pre (delta D)} {B E : Pre (delta C)}
variable (F : Index V W)

abbrev along : Index (lattice D) (lattice C) := Row.expand F.full
abbrev rise (Y : Pre (delta D)) := (along F).rightObj Y
abbrev descend (B : Pre (delta C)) := B.pull (along F).toFun

abbrev lane (B : Pre (delta C)) (a : Nat) := rowAt (rows B) a
abbrev laneMap (p : Transform B E) (i : Nat) : Transform (lane B i) (lane E i) :=
  rowMap (arrow (lattice C) p) i

def move (B : Pre (delta C)) (u : Arrow a b) : Transform (lane B b) (lane B a) where
  val t := B.act (x := (a,t)) (y := (b,t)) (u,C.unit t)
  natural := by
    intro x y m f t
    refine (B.comp (x := (a,x)) (y := (b,x)) (z := (b,y)) (u,C.unit x) (Arrow.ident b,f) t).trans ?_
    refine Eq.trans ?_ (B.comp (x := (a,x)) (y := (a,y)) (z := (b,y)) (Arrow.ident a,f) (u,C.unit y) t).symm
    exact congrArg (fun v => (B.act (x := (a,x)) (y := (b,y)) v).app t)
      (Prod.ext rfl ((C.left f).trans (C.right f).symm))

theorem move_id (B : Pre (delta C)) (a) : move B (Arrow.ident a) = Transform.id (lane B a) :=
  Transform.ext fun x _ t => B.ident (x := (a,x)) t

theorem move_comp (B : Pre (delta C)) (u : Arrow a b) (v : Arrow b d) :
    (move B v).thenMap (move B u) = move B (u.comp v) :=
  Transform.ext fun x _ t => (B.comp (x := (a,x)) (y := (b,x)) (z := (d,x)) (u,C.unit x)
    (v,C.unit x) t).trans (congrArg (fun f => (B.act (x := (a,x)) (y := (d,x)) f).app t)
      (Prod.ext rfl (C.left _)))

theorem move_natural (p : Transform B E) (u : Arrow a b) :
    (move B u).thenMap (laneMap p a) = (laneMap p b).thenMap (move E u) :=
  Transform.ext fun x _ z => p.natural (x := (a,x)) (y := (b,x)) (u,C.unit x) z

theorem move_descend (B : Pre (delta C)) (u : Arrow a b) :
    move (descend F B) u = (move B u).pull F.toFun := by
  apply Transform.ext
  intro t m z
  exact congrArg (fun f => (B.act (x := (a,F.obj t)) (y := (b,F.obj t)) f).app z)
    (Prod.ext rfl (F.ident t))

end InnerIndex

end Full

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
