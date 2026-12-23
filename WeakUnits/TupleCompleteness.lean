module
public import WeakUnits.TupleProducts

@[expose] public section

/-! # All tuple fibres of a complete n-fold model are complete with truncated top homs -/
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

theorem TopHoms.products (k : ∀ i, InjectiveFibrant (E i)) (h : ∀ i, TopHoms (E i)) :
    TopHoms (fullProd E) := by
  induction n with
  | zero => exact truncated_prod (D := fun i => (E i).obj ()) h
  | succ n ih =>
    intro z
    have d (i : I) : InjectiveFibrant (fibre (E i) (Tuple.send (project E i) z)) :=
      Tuple.injective (k i) _
    exact TopHoms.pull (Tuple.injective (Assembly.injective k) z) (Assembly.injective d)
      (Tuple.split z) (fun x => .of_iso (Tuple.splitIso z x)) (ih d (fun i => h i _))

theorem Fold.onTuple (k : Fold (n+1) R) (z : Tuple.Points (C := product n) R m) :
    Fold n (fibre R z) :=
  Fold.pull (Fold.products (E := fun i => fibre R (Tuple.edge z i))
    (fun _ => homs_fold k _)) (Tuple.injective k.injective z)
    (Tuple.segal R z) (Tuple.segal_equiv k.injective k.1.spines z)

theorem TopHoms.onTuple (h : TopHoms R) (k : Fold (n+1) R)
    (z : Tuple.Points (C := product n) R m) : TopHoms (fibre R z) := by
  have d (i : Fin m) : InjectiveFibrant (fibre R (Tuple.edge z i)) :=
    Tuple.injective k.injective _
  exact TopHoms.pull (Tuple.injective k.injective z) (Assembly.injective d)
    (Tuple.segal R z) (Tuple.segal_equiv k.injective k.1.spines z)
    (TopHoms.products d (fun _ => h _))
end Multi
end
end Rect

end Positive
end WeakUnits.Theta
