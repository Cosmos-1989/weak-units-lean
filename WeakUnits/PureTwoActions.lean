module
public import WeakUnits.PureTwoSelector
public import WeakUnits.TwoIntrinsic
public import WeakUnits.NativeSelectorProduct

@[expose] public section

variable {width : Nat}

/-! # Both strict actions of an arbitrary two-dimensional selector -/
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


namespace AtTwo
open PointModel
variable {L : Layer A.next} {K : Layer L.next} {Y : Layer K.next} {j : d+1 < width} {l : d+2 < width}
  {F : FamilyOf (n := 3) (extend h (extend j (extend l (Native.constant Y (site 0)))))}
  {k : ProductCompatible (down (down (down F)))}
  (u : LayerTest (n := 0) (down (down F)) k)
  (v : LayerTest (n := 1) (down F) u.products)
  (w : Closed h (down F) a) (p : Cells.Hom L x x)
  (r : Choice2 j l p Y)

theorem left_cells (y : A.X a) :
    Pointwise (send (leftAction (table h w) x y (r.marked u v))) ↔
    Binary.left2 j l (b := ()) (high h x x y) r.cells := by
  have e : Binary.Computes (leftAction (table h w) x y (r.marked u v))
      (Binary.left (n := 2) (b := ()) (high h x x y) (Binary.action2 j l r.cells)) :=
    fun t s q => strict_left (t := t) w (r.marked u v) s q
  exact e.iff.trans (Binary.left_two u v (b := ()) _ r.cells ⟨_,e⟩)

theorem right_cells (y : A.X a) :
    Pointwise (send (rightAction (table h w) y x (r.marked u v))) ↔
    Binary.right2 j l (b := ()) (high h y x x) r.cells := by
  have e : Binary.Computes (rightAction (table h w) y x (r.marked u v))
      (Binary.right (n := 2) (b := ()) (high h y x x) (Binary.action2 j l r.cells)) :=
    fun t q s => strict_right (t := t) w (r.marked u v) s q
  exact e.iff.trans (Binary.right_two u v (b := ()) _ r.cells ⟨_,e⟩)

abbrev node (Y : Layer K.next) (l : d+2 < width) (p : Cells.Hom L x x) :=
  String.point (extend l (Native.constant Y (site 0))) p

include u v in
theorem idem :
    ClassOf (down F) (bd x x)
      (mul (n := 2) (x := x) (y := x) (z := x)
        (N := extend j (extend l (Native.constant Y (site 0)))) h (node Y l p) (node Y l p))
      (node Y l p) ↔
    Binary.adjacent2 K Y j l (bd x x) (L.op (high h x x x) p p) p := by
  have e : mul (n := 2) (x := x) (y := x) (z := x)
      (N := extend j (extend l (Native.constant Y (site 0)))) h (node Y l p) (node Y l p) =
      node Y l (L.op (high h x x x) p p) :=
    String.ext (fun _ _ => rfl) (fun i => Fin.elim0 i)
  rw [e,← Binary.two_related u v]
  exact Iff.rfl

end AtTwo

end Arrays
end Labels
end Native
end
end WeakUnits.Cells
