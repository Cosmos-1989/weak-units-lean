module
public import WeakUnits.TupleCompleteness
public import WeakUnits.DwyerKan

@[expose] public section

/-! # Comparing essential surjectivity in the two complete models -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}


namespace Rect
noncomputable section
open Boundary (Good under suspended closed)
open Pasting (StringDiagram KanObject HEquiv SimpIso)
open Outer (CompleteSegal)
variable {X Y : Pre (theta n)} {A : Boundary (restrict (site n) X) K}
    {B : Boundary (restrict (site n) Y) L}

namespace Multi
open Prolong (lattice rowAt rowMap Segal row_injective)
open Prolong.Full (rows Layer Regular AxisComplete sample sampleModel recover)
open Prolong.Full.InnerIndex (descend rise lane laneMap)
open Row (fibrantModel replace replace_equiv replace_fibrant replace_iff fibrantMap)
variable {U Z : Pre (product n)}

open Ordinary (RelFun Relative)
open Ordinary Rezk
open Tamsamani.Recursive (Closed homotopyLeg)

open Pasting (Truncated)
open Outer (ob)
open Outer.Action (hom)

open Tuple (Points fibre)

open Assembly (fullProd project gather)
open Pasting.Families (pi)
variable {I : Type} {E : I → Pre (product n)} {R : Pre (product (n+1))}

open Tuple (atObject designate names compareHom induced send compare_equiv)
open Outer.DK (onHom Essential FullyFaithful sends)
variable {R S : Pre (product (n+1))} (p : Transform R S)

abbrev objects (R : Pre (product (n+1))) := R.obj (0,(product n).pt)

def Onto := ∀ y : (objects S).obj 0, ∃ x : (objects R).obj 0,
  (objects S).cls ((p.val (0,(product n).pt)).app x) = (objects S).cls y

def OnHoms := ∀ z : Tuple.Points R 1, ∀ t, HEquiv ((induced p z).val t)

abbrev atObjects (R : Pre (product (n+1))) : Map (ob (extension R)) (objects R) :=
  atObject (rho n) (X := extension R) (T := R) (evaluation R) (product n).pt

theorem atObjects_equiv (k : Fold (n+1) R) : HEquiv (atObjects R) :=
  Tuple.object_equiv (rho n) (X := extension R) (T := R) (evaluation R) k.counit _

theorem eval_square (t : (product (n+1)).Obj)
    (x : ((multi (extension R)).obj t).obj m) :
    ((evaluation S).val t).app (((fromAxis p).pull (rho (n+1)).toFun).val t |>.app x) =
      (p.val t).app (((evaluation R).val t).app x) :=
  congrArg (fun f => (Transform.val f t).app x) ((rho (n+1)).eval_natural p)

theorem atObjects_square (x : (ob (extension R)).obj 0) :
    (atObjects S).app (sends (fromAxis p) x) =
      (p.val (0,(product n).pt)).app ((atObjects R).app x) :=
  (congrArg ((evaluation S).val (0,(product n).pt)).app
    ((fromAxis p).natural ((theta (n+1)).last _) x).symm).trans
    (eval_square p _ _)

theorem essential (k : Fold (n+1) R) (l : Fold (n+1) S) (o : Onto p) :
    Essential (C := theta n) (fromAxis p) := by
  intro y
  obtain ⟨v,u⟩ := o ((atObjects S).app y)
  obtain ⟨x,e⟩ := (atObjects_equiv k).onto v
  exact ⟨x,(atObjects_equiv l).one
    ((congrArg (objects S).cls (atObjects_square p x)).trans
      ((congrArg (p.val (0,(product n).pt)).components e).trans u))⟩
end Multi
end
end Rect

end Positive
end WeakUnits.Theta
