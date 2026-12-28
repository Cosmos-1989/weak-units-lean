module
public import WeakUnits.MixedPointResolutions

@[expose] public section

variable {width : Nat}

/-! # Testing strict translation by the free two-dimensional point -/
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
  (p : Cells.Hom (atoms (n := 2) (extend j (extend l (Native.constant Y (site 0))))) x x)

include u v in
theorem good : GoodPoint F x (J₂ j l ()) := by
  refine good_point (d := d) (n := 2) (by omega) (Mixed.extend_ready v
    (Mixed.extend_ready u (Mixed.ground _))) ((point₂ j l).point ()) ?_
  exact two_ready (PointModel.vertex (d+1) width) j l ()

def select : Marking.Hom (J₂ j l ()) (down F (bd x x)) :=
  twoSelector u v (p.node 0 (Nat.le_refl _))

theorem picks : Picks F p (point₂Obj l) (select u v p) :=
  (two_selected u v (p.node 0 (Nat.le_refl _))).trans (String.point_empty p)

theorem strict (w : Closed h (down F) a) :
    WeakAt (U := F) w p ↔ StrictTest (U := F) w p (select u v p) :=
  intrinsic w v.products (good u v) (picks u v p)

include u v in
theorem selectors (w : Closed h (down F) a) :
    (WeakAt (U := F) w p ↔ ∃ f : Marking.Hom (J₂ j l ()) (down F (bd x x)),
      Picks F p (point₂Obj l) f ∧ StrictTest (U := F) w p f) ∧
    (WeakAt (U := F) w p ↔ ∀ f : Marking.Hom (J₂ j l ()) (down F (bd x x)),
      Picks F p (point₂Obj l) f → StrictTest (U := F) w p f) :=
  intrinsic_quantifiers w v.products (good u v) ⟨select u v p,picks u v p⟩

end AtTwo

end Arrays
end Labels
end Native
end
end WeakUnits.Cells
