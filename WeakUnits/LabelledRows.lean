module
public import WeakUnits.InnerRows
public import WeakUnits.LoopWitnesses

@[expose] public section

/-! # The endpoint labels of an edge before and after rectangular replacement -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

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

open Unital.Extension.Pin (Inner inner family)
open Outer (CompleteSegal)
open Pasting (discrete)
open Row (level)
variable {R : Space (lattice C)} {I : Type} (B : Objects R (discrete I))

namespace Rows
open Pasting (Sub)
open Pasting.ComponentsOf (Closed cut)
open Unital.Extension (node)
open Unital.Extension.Pin
variable {u v w : I}

def atEnd (t : C.Obj) (i : Fin 2) : Map (R.obj (1,t)) (discrete I) :=
  (vread R t i).thenMap (B.iso t).to

def band (t : C.Obj) (u v : I) : Sub (R.obj (1,t)) where
  has x := (atEnd B t 0).app x = u ∧ (atEnd B t 1).app x = v
  stable f x h := ⟨((atEnd B t 0).natural f x).trans h.1,((atEnd B t 1).natural f x).trans h.2⟩

theorem band_closed (t : C.Obj) (u v : I) : Closed (band B t u v) := by
  intro l m x y e h
  have r (i : Fin 2) : (atEnd B t i).app y = (atEnd B t i).app x :=
    ((atEnd B t i).descend_eq _).symm.trans ((congrArg (atEnd B t i).descend e.symm).trans
      ((atEnd B t i).descend_eq _))
  exact ⟨(r _).trans h.1,(r _).trans h.2⟩

def root : SimpIso ((rectified R).obj (pt C)) (discrete I) :=
  (overObject (replacedObjects B) C.pt).seq ((replacedObjects B).iso C.pt)

def name (a : Obj (rectified R)) : I := (root B).to.app (m := 0) a

def arrowMap : Transform (rowAt R 1) (inner (rectified R)) :=
  (rowMap (Ran.eta R) 1).thenMap (fillInner (replacedObjects B))

theorem arrow_equiv (t : C.Obj) : HEquiv ((arrowMap B).val t) :=
  (Ran.unit_id R (1,t)).comp (.of_iso (overArrow (replacedObjects B) t).symm)

theorem change_root (t : C.Obj) (x : ((rectified R).obj (pt C)).obj n) :
    (root B).to.app x = ((replacedObjects B).iso t).to.app
      ((overObject (replacedObjects B) t).to.app x) := by
  let O := replacedObjects B
  let y := (O.iso C.pt).to.app ((small O (b := 0) (Nat.zero_le _) C.pt).to.app x)
  exact ((O.iso C.pt).right y).trans ((O.iso t).right y).symm

theorem names (t : C.Obj) (i : Fin 2) (x : (R.obj (1,t)).obj n) :
    (root B).to.app ((node (rectified R) (susp t) i).app (((arrowMap B).val t).app x)) =
      (atEnd B t i).app x := by
  let O := replacedObjects B
  refine (change_root B t _).trans ((congrArg (O.iso t).to.app (a₂ := ((Ran.eta R).val (0,t)).app ((vread R t i).app x)) ?_).trans ?_)
  · exact (corner_square O (t := t) i _).trans
      ((congrArg (vread (Ran.replace R) t i).app
        ((overArrow O t).right (((Ran.eta R).val (1,t)).app x))).trans
          (vnatural (Ran.eta R) t i x).symm)
  exact congrArg (B.iso t).to.app ((fixedZero B t).right _)

end Rows

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
