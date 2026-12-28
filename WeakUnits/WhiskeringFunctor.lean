module
public import WeakUnits.OneMapCriterion

@[expose] public section

variable {width : Nat}

/-! # Whiskering by the actual identity over a selected object -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d width} {T : Signature C d width}
    {f : FaceMap S T} {a : B}
noncomputable section

open Theta.Positive Family
namespace Native

open Outer (CompleteSegal ob)
open Outer.Action (hom atPair)
open Disks (globes)
open Realization (insert realize send marked Pointwise)
namespace Labels
variable {A : Layer S} {N : System A.next (site n)}
    {h : d < width} {e : A.Ends}
    {R H : (theta n).Obj}

namespace Arrays
open Rect (block uniform)
open Rect.Prolong
open Rect.Prolong.Tables (Names Face sub MarkedTable links flags)
open Unital.Ordinal (atVertex)
open Unital.Extension.Pin (unitStep)
open Row (ord)
variable {g l m : Nat} {r s t : (theta n).Obj}
  {x y z : A.X a}

open Rect.Prolong.Tables (ProductCompatible)
open Assembly (stable)

open Theta.Positive.Selector

namespace AtOne
open PointModel OneMap
variable {L : Layer A.next} {K : Layer L.next} {j : d+1 < width}
  {F : FamilyOf (n := 2) (extend h (extend j (Native.constant K (site 0))))}
  {k : ProductCompatible (down (down F))}
  (u : LayerTest (n := 0) (down F) k) (w : Closed h (down F) a)
  (p : Cells.Hom L x x)

abbrev atUnit := u.unit (a := bd x x) p

def name : Marking.Hom (J₁ j ()) (down F (bd x x)) :=
  oneSelector u.marks (u.unit_acts p)

theorem on_vertex (r : (((extend j (Native.constant (indiscrete (PointModel.vertex (d+1) width).next) (site 0))).space ()).obj (theta 1).pt).obj 0) :
    ((name u p).map.val (theta 1).pt).app (m := 0) r = OneMap.node K p := by
  have g := (terminal j).all_eq _ 0 r (pointObj (d := d+1))
  exact (congrArg _ g).trans (one_selected u.marks (u.unit_acts p))

theorem on_edge (r : (((extend j (Native.constant (indiscrete (PointModel.vertex (d+1) width).next) (site 0))).space ()).obj (susp (theta 0).pt)).obj 0) :
    ((name u p).map.val (susp (theta 0).pt)).app (m := 0) r = OneMap.edge K (atUnit u p) := by
  let z := OneMap.edge (indiscrete (PointModel.vertex (d+1) width).next) (a := ()) (x := ()) (y := ()) ()
  have g := (terminal j).all_eq _ 0 r z
  exact (congrArg _ g).trans (String.bead_map (x := (theta 0).pt)
    (b := bd (A := PointModel.vertex (d+1) width) (a := ()) () ())
    (topMap (oneArrow (atUnit u p) (idempotent (u.unit_acts p)))) ())

end AtOne

end Arrays
end Labels
end Native
end
end WeakUnits.Cells
