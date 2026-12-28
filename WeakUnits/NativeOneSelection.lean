module
public import WeakUnits.PointSelectorMaps
public import WeakUnits.PointProjections

@[expose] public section

variable {width : Nat}

/-! # The strict selector and the two explicit tests on ordinary hom categories -/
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
namespace PointModel
open Pasting (HEquiv)
open Pasting.Translation (IsPoint)

variable (h : d < width)

abbrev pointObj := String.point (Native.constant (indiscrete (vertex d width).next) (site 0)) (a := ()) ()

def terminal : Terminal (J₁ h ()) where
  atLevel _ _ := ⟨fun _ _ => (),fun _ => ()⟩
  all_eq _ _ v w := String.ext (fun _ _ => Subsingleton.elim (α := Unit) _ _)
    (fun _ => heq_of_eq (Subsingleton.elim (α := Unit) _ _))
  marks := by
    intro i t
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨(),(),String.ext (fun _ _ => Subsingleton.elim (α := Unit) _ _)
      (fun _ => heq_of_eq (Subsingleton.elim (α := Unit) _ _))⟩
  point := (point₁ h).point ()

end PointModel

namespace AtOne
open PointModel
variable {L : Layer A.next} {K : Layer L.next} {j : d+1 < width}
  {F : FamilyOf (n := 2) (extend h (extend j (Native.constant K (site 0))))}

theorem good : GoodPoint F x (J₁ j ()) :=
  ⟨(terminal j).point,fun _ => (terminal j).left _,fun _ => (terminal j).right _⟩

variable {k : ProductCompatible (down (down F))}
  (u : LayerTest (n := 0) (down F) k)
  (p : Cells.Hom (atoms (n := 1) (extend j (Native.constant K (site 0)))) x x)

def select : Marking.Hom (J₁ j ()) (down F (bd x x)) :=
  oneSelector u.marks (u.unit_acts (p.node 0 (Nat.le_refl _)))

theorem picks : Picks F p (pointObj (d := d+1)) (select u p) :=
  (one_selected u.marks (u.unit_acts (p.node 0 (Nat.le_refl _)))).trans
    (String.point_empty p)

theorem strict (w : Closed h (down F) a) :
    WeakAt (U := F) w p ↔ StrictTest (U := F) w p (select u p) :=
  intrinsic w u.products good (picks u p)

include u in
theorem selectors (w : Closed h (down F) a) :
    (WeakAt (U := F) w p ↔ ∃ f : Marking.Hom (J₁ j ()) (down F (bd x x)),
      Picks F p (pointObj (d := d+1)) f ∧ StrictTest (U := F) w p f) ∧
    (WeakAt (U := F) w p ↔ ∀ f : Marking.Hom (J₁ j ()) (down F (bd x x)),
      Picks F p (pointObj (d := d+1)) f → StrictTest (U := F) w p f) :=
  intrinsic_quantifiers w u.products good ⟨select u p,picks u p⟩

end AtOne

end Arrays
end Labels
end Native
end
end WeakUnits.Cells
