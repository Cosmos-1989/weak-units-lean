module
public import WeakUnits.PureThreeActions

@[expose] public section

/-! # The cell criterion for each chosen three-dimensional selector -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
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
    {h : d < 4} {e : A.Ends}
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


namespace AtThree
open PointModel
variable {L : Layer A.next} {K : Layer L.next} {Y : Layer K.next} {Z : Layer Y.next}
    {j : d+1 < 4} {l : d+2 < 4} {o : d+3 < 4}
    {F : FamilyOf (n := 4) (extend h (extend j (extend l (extend o (Native.constant Z (site 0))))))}
    {k : ProductCompatible (down (down (down (down F))))}
    (u : LayerTest (n := 0) (down (down (down F))) k)
    (v : LayerTest (n := 1) (down (down F)) u.products)
    (c : LayerTest (n := 2) (down F) v.products)
    (w : Closed h (down F) a) (p : Cells.Hom L x x)
    (r : Choice3 j l o p Z)

def Algebraic (h : d < 4) (j : d+1 < 4) (l : d+2 < 4) (o : d+3 < 4) (p : Cells.Hom L x x)
    (r : Choice3 j l o p Z) : Prop :=
  Binary.adjacent3 K Y Z j l o (bd x x) (L.op (high h x x x) p p) p ∧
    (∀ y : A.X a, Binary.left3 j l o (b := ()) (high h x x y) r.cells) ∧
    ∀ y : A.X a, Binary.right3 j l o (b := ()) (high h y x x) r.cells

include u v c in
theorem algebraic :
    WeakAt (U := F) w (node Z l o p) ↔ Algebraic h j l o p r := by
  have e : Picks F (node Z l o p) (Choice3.point l o) (r.marked u v c) := r.picks u v c
  refine (intrinsic w c.products (good u v c) e).trans ?_
  exact and_congr (idem u v c p) (and_congr
    (forall_congr' (left_cells u v c w p r)) (forall_congr' (right_cells u v c w p r)))

end AtThree

end Arrays
end Labels
end Native
end
end WeakUnits.Cells
