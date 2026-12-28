module
public import WeakUnits.PureThreeSelector

@[expose] public section

variable {width : Nat}

/-! # Actions of a strict three-dimensional selector -/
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


namespace AtThree
open PointModel
variable {L : Layer A.next} {K : Layer L.next} {Y : Layer K.next} {Z : Layer Y.next}
    {j : d+1 < width} {l : d+2 < width} {o : d+3 < width}
    {F : FamilyOf (n := 4) (extend h (extend j (extend l (extend o (Native.constant Z (site 0))))))}
    {k : ProductCompatible (down (down (down (down F))))}
    (u : LayerTest (n := 0) (down (down (down F))) k)
    (v : LayerTest (n := 1) (down (down F)) u.products)
    (c : LayerTest (n := 2) (down F) v.products)
    (w : Closed h (down F) a) (p : Cells.Hom L x x)
    (r : Choice3 j l o p Z)

include u v c in
theorem good : GoodPoint F x (J₃ j l o ()) := by
  refine good_point (d := d) (n := 3) (by omega) (Mixed.extend_ready c
    (Mixed.extend_ready v (Mixed.extend_ready u (Mixed.ground _)))) ((point₃ j l o).point ()) ?_
  exact three_ready (PointModel.vertex (d+1) width) j l o ()

theorem left_cells (y : A.X a) :
    Pointwise (send (leftAction (table h w) x y (r.marked u v c))) ↔
    Binary.left3 j l o (b := ()) (high h x x y) r.cells := by
  have e : Binary.Computes (leftAction (table h w) x y (r.marked u v c))
      (Binary.left (n := 3) (b := ()) (high h x x y) (Binary.action3 j l o r.cells)) :=
    fun t s q => strict_left (t := t) w (r.marked u v c) s q
  exact e.iff.trans (Binary.left_three u v c (b := ()) _ r.cells ⟨_,e⟩)

theorem right_cells (y : A.X a) :
    Pointwise (send (rightAction (table h w) y x (r.marked u v c))) ↔
    Binary.right3 j l o (b := ()) (high h y x x) r.cells := by
  have e : Binary.Computes (rightAction (table h w) y x (r.marked u v c))
      (Binary.right (n := 3) (b := ()) (high h y x x) (Binary.action3 j l o r.cells)) :=
    fun t q s => strict_right (t := t) w (r.marked u v c) s q
  exact e.iff.trans (Binary.right_three u v c (b := ()) _ r.cells ⟨_,e⟩)

abbrev node (Z : Layer Y.next) (l : d+2 < width) (o : d+3 < width) (p : Cells.Hom L x x) :=
  String.point (extend l (extend o (Native.constant Z (site 0)))) p

include u v c in
theorem idem :
    ClassOf (down F) (bd x x)
      (mul (n := 3) (x := x) (y := x) (z := x)
        (N := extend j (extend l (extend o (Native.constant Z (site 0))))) h (node Z l o p) (node Z l o p))
      (node Z l o p) ↔
    Binary.adjacent3 K Y Z j l o (bd x x) (L.op (high h x x x) p p) p := by
  have e : mul (n := 3) (x := x) (y := x) (z := x)
      (N := extend j (extend l (extend o (Native.constant Z (site 0))))) h (node Z l o p) (node Z l o p) =
      node Z l o (L.op (high h x x x) p p) :=
    String.ext (fun _ _ => rfl) (fun i => Fin.elim0 i)
  erw [e,← Binary.three_related u v c]
  exact Iff.rfl

end AtThree

end Arrays
end Labels
end Native
end
end WeakUnits.Cells
