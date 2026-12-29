module
public import WeakUnits.WeakUnivalence
public import WeakUnits.UnresolvedDiagonal

@[expose] public section

/-! # Completeness of a categorical algebra directly from its labelled values -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Pasting (Arrow Simp Map HEquiv KanObject KanFibration SimpIso)
open Ordinary (Relative RelFun LocalizedInverses)
open Bisimplex.Total.Families
noncomputable section
variable {C : Cat} {m n p k l : Nat} {x y t : C.Obj} {S T : Simp}

variable {M N : Bundle C} {A B : Diagram C}
open Prolong
open Prolong.Full (rows)
open Pasting (TrivialFibration)
variable {X Y Z : Pre (delta C)}
open Prolong.Full.InnerIndex (lane laneMap)
open Theta.Direct.Grid (Global)
open Ordinary (Change Zigzag)

open Pasting (WeakMap KanTest Sub)
open Prolong.Full (axis identityAt side AxisComplete axis_transport axis_natural)
namespace Diagram
open Inverses (src)
open IndexedFamily (includeDiagonal include_weak over_diagonal)

/-- Degree k in the simplicial space of m-strings is the dependent sum
over the k-simplices of the string of objects. No replacement is used. -/
abbrev gather (A : Diagram C) := A.family.diagonal

theorem simplex_formula (A : Diagram C) (x : C.Obj) (m k : Nat) :
    ((gather A).obj (m,x)).obj k =
      (Σ z : Points (objects A) m k, (A.values.obj (cell A z x)).obj k) := rfl

def objectLabels (A : Diagram C) : Map (axis (gather A) 0) (objects A) :=
  (A.family.project.val (0,C.pt)).thenMap (single _).to

abbrev equivalences (A : Diagram C) := (Inverses.arrows (gather A)).toSimp

def domain (A : Diagram C) : Map (equivalences A) (objects A) :=
  (src (gather A)).thenMap (objectLabels A)

theorem domain_formula (A : Diagram C) (t : (equivalences A).obj n) :
    (domain A).app t = t.val.fst 0 :=
  congrFun (A.family.project.natural (x := (0,C.pt)) (y := (1,C.pt))
    (Arrow.pick 0,C.unit C.pt) t.val) 0

def Complete (A : Diagram C) := WeakMap (domain A)

abbrev resolved (A : Diagram C) : Bundle C := (total C).obj A

theorem object_compare (A : Diagram C) :
    ((includeDiagonal A.family).val (0,C.pt)).thenMap (objectMap (resolved A) C.pt) =
      objectLabels A :=
  Map.ext fun t => congrArg (fun p : Transform (gather A) (strings C (objects A)) =>
    (p.val (0,C.pt)).app t 0) (over_diagonal A.family)

theorem labels_weak (s : Based (resolved A)) : KanTest (objectLabels A) := by
  rw [← object_compare]
  exact KanTest.comp ((Pasting.weakMap_iff _).mp (include_weak A.family _))
    (KanTest.of_equiv (objects_weak s _))

theorem complete_iff (s : Based (resolved A)) :
    Complete A ↔ AxisComplete (resolved A).space := by
  have w (i) : KanTest ((includeDiagonal A.family).val i) :=
    (Pasting.weakMap_iff _).mp (include_weak A.family i)
  exact (Pasting.weakMap_iff _).trans ((Inverses.source_criterion _ (labels_weak s)).trans
    ((Inverses.transport (includeDiagonal A.family) (w _) (w _) (w _)).trans
      (Inverses.unit_test (X := (resolved A).space)
        (total_kan (resolved A) _) (total_kan (resolved A) _))))

end Diagram
end
end WeakUnits.Theta.Positive.Rect.Algebra
